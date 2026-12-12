//! The parser specification: the composition of the layers.

use crate::block::*;
use crate::lex::*;
use crate::trim::*;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// The tree the specification reads from the source, or the error.
pub open spec fn parse_source(cs: Seq<char>) -> Result<SNodes, Error> {
    match lex(cs) {
        Err(e) => Err(e),
        Ok(toks) => match parse_items(apply_trim(toks)) {
            None => Err(Error::Parse),
            Some(n) => Ok(n),
        },
    }
}


/// The characters of `s`.
pub fn chars_of(s: &str) -> (v: Vec<char>)
    ensures v@ == s@,
{
    let mut v: Vec<char> = Vec::with_capacity(s.len());
    let mut it = s.chars();
    let ghost mut idx: int = 0;
    let mut done = false;
    while !done
        invariant
            0 <= idx <= s@.len(),
            vstd::std_specs::iter::IteratorSpec::remaining(&it) == s@.subrange(idx, s@.len() as int),
            v@ == s@.subrange(0, idx),
            done ==> vstd::std_specs::iter::IteratorSpec::remaining(&it).len() == 0,
        decreases (s@.len() as int - idx) + (if done { 0int } else { 1int }),
    {
        let item = it.next();
        if let Some(c) = item {
            v.push(c);
            proof {
                assert(c == s@[idx]);
                assert(s@.subrange(0, idx + 1) =~= s@.subrange(0, idx).push(s@[idx]));
                idx = idx + 1;
            }
        } else {
            done = true;
        }
    }
    proof { assert(s@.subrange(0, idx) =~= s@); }
    v
}

/// `parse_source`.
pub fn parse_chars(cs: &Vec<char>) -> (r: Result<Nodes, Error>)
    ensures
        match r {
            Ok(n) => parse_source(cs@) == Ok::<SNodes, Error>(view_nodes(n)),
            Err(e) => parse_source(cs@) == Err::<SNodes, Error>(e),
        },
{
    let toks = match lex_exec(cs) {
        Ok(t) => t,
        Err(_) => return Err(Error::Parse),
    };
    let items = trim_exec(&toks);
    match parse_items_exec(&items) {
        Ok(n) => Ok(n),
        Err(_) => Err(Error::Parse),
    }
}

} // verus!

/// Why a template does not parse, and where.
pub enum ParseFailure {
    /// A `{[` that is never closed, at this character of the source.
    Unclosed(usize),
    /// The tag that is the item with this number does not read or does not
    /// fit the blocks before it; or, if the number is that of the items,
    /// blocks are still open at the end.
    Item { index: usize, items: Vec<crate::trim::Item> },
}

/// `parse_chars`, keeping what locates the nodes and the failures: the
/// items (with the place of each in the source) the tree was built from.
///
/// The tree is the one `parse_chars` gives; the items are the verified
/// lexer's and trimmer's. The places are not part of what is proved.
pub fn parse_detailed(
    cs: &Vec<char>,
) -> Result<(Nodes, Vec<crate::trim::Item>), ParseFailure> {
    let toks = lex_exec(cs).map_err(ParseFailure::Unclosed)?;
    let items = trim_exec(&toks);
    match parse_items_exec(&items) {
        Ok(nodes) => Ok((nodes, items)),
        Err(index) => Err(ParseFailure::Item { index, items }),
    }
}
