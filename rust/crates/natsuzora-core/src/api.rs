//! The whole pipeline: source text and data in, HTML out.
//!
//! `parse_source` composes the layers (lex, trim, tag parsing, blocks);
//! `render_source` evaluates the result. Each layer is proved equal to
//! its specification, so the pair is proved equal to the composition of
//! the specification functions.
//!
//! Not yet covered: `include`. A template with an `include` tag is
//! rejected as a parse error, which the Lean reference does not do.

use crate::eval::*;
use crate::parse::*;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// Read and render a template against the root object `root`.
///
/// The result is exactly what the specification says: the text of
/// `eval_nodes` over the tree `parse_source` reads, or the first error.
pub fn render_source(
    src: &str,
    root: &Vec<(String, Value)>,
    partials: &Vec<(String, String)>,
) -> (r: Result<String, Error>)
    ensures
        match r {
            Ok(s) => match parse_source(src@) {
                Ok(n) => eval_nodes(start_env(root@, partials@), n)
                    == Ok::<Seq<char>, Error>(s@),
                Err(_) => false,
            },
            Err(e) => match parse_source(src@) {
                Ok(n) => eval_nodes(start_env(root@, partials@), n)
                    == Err::<Seq<char>, Error>(e),
                Err(pe) => pe == e,
            },
        },
{
    let cs = chars_of(src);
    match parse_chars(&cs) {
        Err(e) => Err(e),
        Ok(nodes) => render(root, partials, &nodes),
    }
}

} // verus!
