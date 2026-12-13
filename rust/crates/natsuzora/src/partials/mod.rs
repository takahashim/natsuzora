//! Partials: reading, parsing and keeping the templates that `include` names.

mod source;

use crate::ast::{IncludeLoader, LoaderError, Template};
use crate::error::{NatsuzoraError, Result};
use source::PartialSource;
use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, OnceLock, PoisonError, RwLock};

/// Partials kept by name once they are read and parsed.
struct Kept<T> {
    by_name: RwLock<HashMap<String, Arc<T>>>,
}

impl<T> Kept<T> {
    fn new() -> Self {
        Self {
            by_name: RwLock::new(HashMap::new()),
        }
    }

    fn find(&self, name: &str) -> Option<Arc<T>> {
        self.by_name
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get(name)
            .map(Arc::clone)
    }

    /// Keep `value` under `name`. Two threads may both parse a partial the
    /// first time; the first to finish is kept, and returned to both.
    fn keep(&self, name: &str, value: Arc<T>) -> Arc<T> {
        let mut by_name = self.by_name.write().unwrap_or_else(PoisonError::into_inner);
        Arc::clone(by_name.entry(name.to_string()).or_insert(value))
    }
}

/// A partial the verified core parsed, and the names its `include` tags give.
pub(crate) struct CoreLoaded {
    pub(crate) tree: crate::core_tree::CoreNodes,
    pub(crate) includes: Vec<String>,
    /// The text it was parsed from.
    pub(crate) source: String,
    /// The AST with locations, of that same text, built when an error in
    /// the partial is explained.
    ast: OnceLock<Option<Template>>,
    /// Its analysis (spec 4.7.6) under each policy it was included with.
    analyses: std::sync::Mutex<Vec<(crate::Policy, Arc<Option<crate::core_tree::CoreAnns>>)>>,
}

impl CoreLoaded {
    /// The AST of the text the core parsed, for locating an error in it.
    /// Built from `source`, not read again: the file may have changed since,
    /// and the core's tree and this AST must be of the same text.
    pub(crate) fn ast(&self) -> Option<&Template> {
        self.ast
            .get_or_init(|| crate::ast::parse(&self.source).ok())
            .as_ref()
    }

    /// Its analysis under `policy` (`partialOk`): the annotations, or `None`
    /// if it is not a partial in context. Kept per policy.
    pub(crate) fn analysis(
        &self,
        policy: &crate::Policy,
        core_policy: &crate::CorePolicy,
    ) -> Arc<Option<crate::core_tree::CoreAnns>> {
        let mut kept = self.analyses.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some((_, found)) = kept.iter().find(|(p, _)| p == policy) {
            return Arc::clone(found);
        }
        let found = Arc::new(crate::core_tree::analyze_partial(core_policy, &self.tree));
        kept.push((policy.clone(), Arc::clone(&found)));
        found
    }
}

/// What `Partials::core_entry` finds.
pub(crate) enum CoreEntry {
    /// Read, parsed and kept.
    Loaded(Arc<CoreLoaded>),
    /// Read, but the core does not parse it. Not kept: it is read again.
    Unparsable,
    /// Not there (or not readable). Not kept.
    Missing,
}

/// A partial a template reaches: its name, and its parsed body (`None` if
/// the core does not parse it).
pub(crate) type Reached = (String, Option<Arc<CoreLoaded>>);

/// What a partial's file holds, for the verified core.
pub(crate) enum PartialText {
    Missing,
    Text(String),
}

/// The partials under an include root, shared by the templates that use
/// them (spec 4.6). A render reads and parses the partials its template can
/// reach (every `include`, in a branch that may not be taken too, and those
/// of the partials it reaches) before it evaluates anything, and keeps them:
/// later renders, of any template sharing this handle, reuse them. A partial
/// that is missing or does not parse is not kept, so each render looks for it
/// again. Edits to a partial on disk after it is kept are not seen; make a
/// new `Partials` to see them.
///
/// Cloning is cheap and shares the cache. `Partials` is `Send + Sync`, so
/// templates using it can render in parallel.
#[derive(Clone)]
pub struct Partials {
    inner: Arc<Inner>,
}

struct Inner {
    source: PartialSource,
    /// The parsed templates with locations, for explaining an error.
    asts: Kept<Template>,
    /// The partials the verified core parsed.
    core: Kept<CoreLoaded>,
}

impl Partials {
    /// The partials under `include_root`, which must exist.
    pub fn new(include_root: impl AsRef<Path>) -> Result<Self> {
        Ok(Self {
            inner: Arc::new(Inner {
                source: PartialSource::new(include_root)?,
                asts: Kept::new(),
                core: Kept::new(),
            }),
        })
    }

    /// The text of the partial `name`, as the verified core reads partials
    /// (spec 2.0, 4.6): `Missing` if the name is not valid, the file is not
    /// there or cannot be read, or the path leaves the include root; bytes
    /// that are not valid UTF-8 read as `{[`, which does not parse.
    pub(crate) fn read_text(&self, name: &str) -> PartialText {
        match self.inner.source.read(name) {
            Ok(bytes) => PartialText::Text(
                String::from_utf8(bytes).unwrap_or_else(|_| "{[".to_string()),
            ),
            Err(_) => PartialText::Missing,
        }
    }

    /// The partial `name` for the verified core: kept after it is first read
    /// and parsed; one that is missing or does not parse is not kept, so it
    /// is looked for again next time.
    pub(crate) fn core_entry(&self, name: &str) -> CoreEntry {
        if let Some(loaded) = self.inner.core.find(name) {
            return CoreEntry::Loaded(loaded);
        }
        let PartialText::Text(text) = self.read_text(name) else {
            return CoreEntry::Missing;
        };
        let Some(tree) = crate::core_tree::parse(&text) else {
            return CoreEntry::Unparsable;
        };
        let loaded = Arc::new(CoreLoaded {
            includes: crate::core_tree::include_names(&tree),
            tree,
            source: text,
            ast: OnceLock::new(),
            analyses: std::sync::Mutex::new(Vec::new()),
        });
        CoreEntry::Loaded(self.inner.core.keep(name, loaded))
    }

    /// The partials a template can reach, by the names its `include` tags and
    /// theirs give: each one the core parses, and each one it does not
    /// (`None`; the core reports a parse error if it is evaluated). One that
    /// is not there is left out, and the core reports an include error if it
    /// is evaluated.
    pub(crate) fn reachable(&self, includes: &[String]) -> Vec<Reached> {
        let mut found: Vec<Reached> = Vec::new();
        // Every name looked up, including those that are not there: a missing
        // partial named by several `include` tags is looked for once.
        let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut queue: Vec<String> = includes.to_vec();
        let mut next = 0;
        while next < queue.len() {
            let name = queue[next].clone();
            next += 1;
            if !seen.insert(name.clone()) {
                continue;
            }
            match self.core_entry(&name) {
                CoreEntry::Loaded(loaded) => {
                    queue.extend(loaded.includes.iter().cloned());
                    found.push((name, Some(loaded)));
                }
                CoreEntry::Unparsable => found.push((name, None)),
                CoreEntry::Missing => {}
            }
        }
        found
    }

    /// The include stack as a trace for error messages.
    pub(crate) fn trace(&self, include_stack: &[String]) -> String {
        let mut parts: Vec<String> = include_stack
            .iter()
            .map(|name| self.describe(name))
            .collect();
        parts.push("current include".to_string());
        parts.join(" > ")
    }

    /// The parsed partial `name` (e.g. `/components/card`), with locations:
    /// kept after it is first read and parsed.
    pub(crate) fn get(&self, name: &str) -> Result<Arc<Template>> {
        if let Some(template) = self.inner.asts.find(name) {
            return Ok(template);
        }
        let template = Arc::new(self.load_and_parse(name)?);
        Ok(self.inner.asts.keep(name, template))
    }

    /// `name (path)`, for the trace of an error in that partial.
    pub(crate) fn describe(&self, name: &str) -> String {
        self.inner.source.describe(name)
    }

    fn load_and_parse(&self, name: &str) -> Result<Template> {
        let bytes = self.inner.source.read(name)?;
        let in_partial = |e: NatsuzoraError| NatsuzoraError::WithIncludeTrace {
            trace: self.describe(name),
            source: Box::new(e),
        };
        // Invalid UTF-8 is a parse error of the partial (spec 2.0), like a syntax error in it.
        let source = crate::error::decode_utf8(&bytes).map_err(in_partial)?;
        // A syntax error inside a partial stays a parse error (spec 6);
        // the include context is carried by the trace wrapper.
        crate::ast::parse(source).map_err(|e| in_partial(NatsuzoraError::ParseError(e)))
    }
}

impl IncludeLoader for Partials {
    fn load(&mut self, name: &str) -> std::result::Result<Template, LoaderError> {
        self.get(name)
            .map(|template| Template::clone(&template))
            .map_err(|e| Box::new(e) as LoaderError)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_partials_are_send_and_sync() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<Partials>();
    }
}
