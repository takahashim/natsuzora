//! The whole pipeline: source text and data in, HTML out.
//!
//! `parse_source` composes the layers (lex, trim, tag parsing, blocks);
//! `render_source` evaluates the result. Each layer is proved equal to
//! its specification, so the pair is proved equal to the composition of
//! the specification functions.
//!
//! Not yet covered: `include`. A template with an `include` tag is
//! rejected as a parse error, which the Lean reference does not do.

use crate::block::*;
use crate::eval::*;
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
    let mut v: Vec<char> = Vec::new();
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
        Err(e) => return Err(e),
    };
    let items = trim_exec(&toks);
    match parse_items_exec(&items) {
        Some(n) => Ok(n),
        None => Err(Error::Parse),
    }
}

/// Read and render a template against the root object `root`.
///
/// The result is exactly what the specification says: the text of
/// `eval_nodes` over the tree `parse_source` reads, or the first error.
pub fn render_source(src: &str, root: &Vec<(String, Value)>) -> (r: Result<String, Error>)
    ensures
        match r {
            Ok(s) => match parse_source(src@) {
                Ok(n) => eval_nodes(Env { root: root@, scopes: Seq::empty() }, n)
                    == Ok::<Seq<char>, Error>(s@),
                Err(_) => false,
            },
            Err(e) => match parse_source(src@) {
                Ok(n) => eval_nodes(Env { root: root@, scopes: Seq::empty() }, n)
                    == Err::<Seq<char>, Error>(e),
                Err(pe) => pe == e,
            },
        },
{
    let cs = chars_of(src);
    match parse_chars(&cs) {
        Err(e) => Err(e),
        Ok(nodes) => render(root, &nodes),
    }
}

} // verus!
