//! The partials as the specification reads them: sources parsed, parsed
//! bodies, and sources given as bytes. These are views for proofs; the code
//! that holds the partials is in `api.rs`.

#[cfg(verus_only)]
use crate::eval::*;
#[cfg(verus_only)]
use crate::html::SPolicy;
#[cfg(verus_only)]
use crate::parse::*;
#[cfg(verus_only)]
use crate::types::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::{decode_utf8, valid_utf8};

verus! {

/// The partials as the specification reads them: each source, parsed
/// (`None` if it does not parse).
pub open spec fn pparse_seq(ps: Seq<(Seq<char>, Seq<char>)>) -> Seq<(Seq<char>, Option<SNodes>)> {
    Seq::new(ps.len(), |k: int| (ps[k].0, match parse_source(ps[k].1) {
        Ok(n) => Some(n),
        Err(_) => None,
    }))
}

/// The names and sources of the partials the executable code holds.
pub open spec fn srcview(ps: Seq<(String, String)>) -> Seq<(Seq<char>, Seq<char>)> {
    Seq::new(ps.len(), |k: int| (ps[k].0@, ps[k].1@))
}

/// The parsed partials the executable code owns, as the spec sees them.
pub open spec fn oview(ps: Seq<(String, Option<(Nodes, Option<Vec<crate::html::Ann>>)>)>) -> Seq<(Seq<char>, Option<SNodes>)> {
    Seq::new(ps.len(), |k: int| (ps[k].0@, match ps[k].1 {
        Some(n) => Some(view_nodes(n.0)),
        None => None,
    }))
}

/// The text of a partial given as bytes (spec 2.0, 4.6.2.1): its characters
/// if the bytes are valid UTF-8, and otherwise `{[`, which cannot be parsed
/// (so the error is reported when the partial is included, not before).
pub open spec fn partial_text(bytes: Seq<u8>) -> Seq<char> {
    if valid_utf8(bytes) { decode_utf8(bytes) } else { seq!['{', '['] }
}

pub open spec fn pbview(ps: Seq<(String, Vec<u8>)>) -> Seq<(Seq<char>, Seq<char>)> {
    Seq::new(ps.len(), |k: int| (ps[k].0@, partial_text(ps[k].1@)))
}

/// The environment a render of byte-given partials starts in.
pub open spec fn byte_env<'a>(root: Seq<(&'a str, Value<'a>)>, partials: Seq<(String, Vec<u8>)>, policy: SPolicy) -> Env<'a> {
    start_env(root, pparse_seq(pbview(partials)), policy)
}

} // verus!
