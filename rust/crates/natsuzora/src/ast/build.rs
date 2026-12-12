//! The AST with locations, built from what the verified core parsed.
//!
//! The core's tree says what the template is; the items it was built from
//! (`Item`) say where each tag and text starts in the source. This walks the
//! tree and the items together, and finds the places inside a tag (the
//! keyword, the path, the name of an argument) by reading the tag's own text,
//! which has already been read by the verified parser. What is not proved is
//! the places: they are compared with the old parser's by the differential
//! tests.

use super::{
    AstNode, EachBlock, IfBlock, IncludeArg, IncludeNode, Location, Modifier, ParseError, Path,
    Template, TextNode, UnlessBlock, UnsecureNode, VariableNode,
};
use natsuzora_core::parse::{chars_of, parse_detailed, ParseFailure};
use natsuzora_core::trim::Item;
use natsuzora_core::types::{Modifier as CoreModifier, Node, Nodes};

/// The source, with the line, column and byte offset of every character.
pub(super) struct Places {
    at: Vec<Location>,
}

impl Places {
    pub(super) fn new(cs: &[char]) -> Self {
        let (mut line, mut column, mut byte) = (1, 1, 0);
        let mut at = Vec::with_capacity(cs.len() + 1);
        for &c in cs {
            at.push(Location::new(line, column, byte));
            if c == '\n' {
                line += 1;
                column = 1;
            } else {
                column += 1;
            }
            byte += c.len_utf8();
        }
        at.push(Location::new(line, column, byte));
        Self { at }
    }

    /// The place of the character with this number (the end of the source if
    /// it is past it).
    pub(super) fn get(&self, index: usize) -> Location {
        self.at[index.min(self.at.len() - 1)]
    }
}

/// Parse a template into the AST with locations.
pub(super) fn parse(source: &str) -> Result<Template, ParseError> {
    let cs = chars_of(source);
    match parse_detailed(&cs) {
        Ok((nodes, items)) => {
            let places = Places::new(&cs);
            let mut next = 0;
            let built = Builder {
                cs: &cs,
                items: &items,
                places: &places,
            }
            .nodes(&nodes, &mut next);
            Ok(Template::new(built, Location::new(1, 1, 0)))
        }
        Err(failure) => Err(match failure {
            ParseFailure::Unclosed(open) => super::diagnose::unclosed(&cs, open),
            ParseFailure::Item { index, items } => super::diagnose::item(&cs, &items, index),
        }),
    }
}

struct Builder<'a> {
    cs: &'a [char],
    items: &'a [Item],
    places: &'a Places,
}

/// The inside of a tag: where it starts in the source, and its characters.
struct Inside<'a> {
    start: usize,
    text: &'a [char],
}

impl Builder<'_> {
    fn nodes(&self, nodes: &Nodes, next: &mut usize) -> Vec<AstNode> {
        let mut out = Vec::new();
        let mut cursor = nodes;
        while let Nodes::Cons(head, tail) = cursor {
            out.push(self.node(head, next));
            cursor = tail;
        }
        out
    }

    /// The tag item the walk is at, taken.
    fn tag(&self, next: &mut usize) -> Inside<'_> {
        let item = self
            .items
            .get(*next)
            .expect("the tree was built from these items");
        *next += 1;
        match item {
            Item::Tag(text, pos) => {
                // `{[`, then a `-` if the tag has the left-trim mark.
                let dash = usize::from(self.cs.get(pos + 2) == Some(&'-'));
                Inside {
                    start: pos + 2 + dash,
                    text,
                }
            }
            Item::Text(..) => panic!("the tree was built from these items"),
        }
    }

    fn at(&self, inside: &Inside<'_>, index: usize) -> Location {
        self.places.get(inside.start + index)
    }

    fn node(&self, node: &Node, next: &mut usize) -> AstNode {
        match node {
            Node::Text(content) => {
                let pos = match &self.items[*next] {
                    Item::Text(_, pos) => *pos,
                    Item::Tag(..) => panic!("the tree was built from these items"),
                };
                *next += 1;
                AstNode::Text(TextNode {
                    content: content.clone(),
                    location: self.places.get(pos),
                })
            }
            Node::Var(path, modifier) => {
                let inside = self.tag(next);
                let first = skip_ws(inside.text, 0);
                let location = self.at(&inside, first);
                AstNode::Variable(VariableNode {
                    path: Path::new(path.clone(), location),
                    modifier: match modifier {
                        CoreModifier::None => Modifier::None,
                        CoreModifier::Nullable => Modifier::Nullable,
                        CoreModifier::Required => Modifier::Required,
                    },
                    location,
                })
            }
            Node::Unsecure(path) => {
                let inside = self.tag(next);
                let first = skip_ws(inside.text, 1 + "unsecure".len());
                AstNode::Unsecure(UnsecureNode {
                    path: Path::new(path.clone(), self.at(&inside, first)),
                    location: self.at(&inside, 0),
                })
            }
            Node::If(path, then_branch, else_branch) => {
                let inside = self.tag(next);
                let (keyword, first) = after_keyword(inside.text, "if");
                let then_nodes = self.nodes(then_branch, next);
                let else_nodes = else_branch.as_ref().map(|branch| {
                    *next += 1; // the `else` tag
                    self.nodes(branch, next)
                });
                *next += 1; // the `/if` tag
                AstNode::If(IfBlock {
                    condition: Path::new(path.clone(), self.at(&inside, first)),
                    then_branch: then_nodes,
                    else_branch: else_nodes,
                    location: self.at(&inside, keyword),
                })
            }
            Node::Unless(path, body) => {
                let inside = self.tag(next);
                let (keyword, first) = after_keyword(inside.text, "unless");
                let body_nodes = self.nodes(body, next);
                *next += 1; // the `/unless` tag
                AstNode::Unless(UnlessBlock {
                    condition: Path::new(path.clone(), self.at(&inside, first)),
                    body: body_nodes,
                    location: self.at(&inside, keyword),
                })
            }
            Node::Each(path, name, body) => {
                let inside = self.tag(next);
                let (keyword, first) = after_keyword(inside.text, "each");
                let body_nodes = self.nodes(body, next);
                *next += 1; // the `/each` tag
                AstNode::Each(EachBlock {
                    collection: Path::new(path.clone(), self.at(&inside, first)),
                    item_ident: name.clone(),
                    body: body_nodes,
                    location: self.at(&inside, keyword),
                })
            }
            Node::Include(name, args) => {
                let inside = self.tag(next);
                // `!include`, whitespace, the name, then the arguments.
                let mut i = skip_ws(inside.text, 1 + "include".len());
                i += name.chars().count();
                let mut built = Vec::with_capacity(args.len());
                for (key, path) in args {
                    i = skip_ws(inside.text, i);
                    let key_at = i;
                    i += key.chars().count();
                    i = skip_ws(inside.text, i); // before `=`
                    i += 1; // `=`
                    i = skip_ws(inside.text, i);
                    let value_at = i;
                    i += path_length(path);
                    built.push(IncludeArg {
                        name: key.clone(),
                        value: Path::new(path.clone(), self.at(&inside, value_at)),
                        location: self.at(&inside, key_at),
                    });
                }
                AstNode::Include(IncludeNode {
                    name: name.clone(),
                    args: built,
                    location: self.at(&inside, 0),
                })
            }
        }
    }
}

fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// The first index at or after `i` that is not whitespace.
fn skip_ws(text: &[char], mut i: usize) -> usize {
    while i < text.len() && is_ws(text[i]) {
        i += 1;
    }
    i
}

/// For `#`, whitespace, `keyword`, whitespace, a path: where the keyword
/// is, and where the path is.
fn after_keyword(text: &[char], keyword: &str) -> (usize, usize) {
    let at = skip_ws(text, 1);
    (at, skip_ws(text, at + keyword.chars().count()))
}

/// The characters a path takes: its segments and the dots between them.
fn path_length(segments: &[String]) -> usize {
    segments.iter().map(|s| s.chars().count()).sum::<usize>() + segments.len().saturating_sub(1)
}
