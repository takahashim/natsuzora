//! The whole pipeline: source text and data in, HTML out.
//!
//! `parse_source` composes the layers (lex, trim, tag parsing, blocks);
//! `render_prepared` evaluates a parsed template. Each layer is proved equal
//! to its specification, so the pair is proved equal to the composition of
//! the specification functions.
//!
//! Partials are parsed once, ahead of the renders (`prepare_partials`), and
//! an `include` reads the parsed body. The specification says the same
//! thing as parsing the partial's source at each `include`: the prepared
//! form is `pparse` of the sources.
//!
//! Input as bytes (`render_bytes`) is decoded with the standard library's
//! UTF-8 check, which is trusted (see `decode_exec`); everything after it
//! is proved.

use crate::data::*;
use crate::eval::*;
use crate::parse::*;
use crate::types::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::{decode_utf8, valid_utf8};

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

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
pub open spec fn oview(ps: Seq<(String, Option<Nodes>)>) -> Seq<(Seq<char>, Option<SNodes>)> {
    Seq::new(ps.len(), |k: int| (ps[k].0@, match ps[k].1 {
        Some(n) => Some(view_nodes(n)),
        None => None,
    }))
}

/// Parse the partials once. Whether a partial reads is known to every
/// `include` of it, which reports a syntax error when the partial does not.
pub fn prepare_partials(partials: &Vec<(String, String)>) -> (r: Vec<(String, Option<Nodes>)>)
    ensures oview(r@) == pparse_seq(srcview(partials@)),
{
    let mut out: Vec<(String, Option<Nodes>)> = Vec::new();
    proof { assert(oview(out@) =~= Seq::<(Seq<char>, Option<SNodes>)>::empty()); }
    let mut k = 0;
    while k < partials.len()
        invariant
            k <= partials@.len(),
            oview(out@) == pparse_seq(srcview(partials@.subrange(0, k as int))),
        decreases partials@.len() - k,
    {
        let name = crate::block::string_of_vec(&chars_of(partials[k].0.as_str()));
        let tree = match parse_chars(&chars_of(partials[k].1.as_str())) {
            Ok(n) => Some(n),
            Err(_) => None,
        };
        let ghost before = oview(out@);
        let ghost vtree = match &tree {
            Some(n) => Some(view_nodes(*n)),
            None => None,
        };
        out.push((name, tree));
        proof {
            let sub1 = partials@.subrange(0, k as int + 1);
            let sub0 = partials@.subrange(0, k as int);
            assert(sub1 =~= sub0.push(partials@[k as int]));
            assert(oview(out@) =~= before.push((partials@[k as int].0@, vtree)));
            assert(pparse_seq(srcview(sub1))
                =~= pparse_seq(srcview(sub0)).push((partials@[k as int].0@, vtree)));
        }
        k += 1;
    }
    proof { assert(partials@.subrange(0, partials@.len() as int) =~= partials@); }
    out
}

/// The prepared partials as borrowed trees, for `render_prepared`.
pub fn borrow_partials<'p>(owned: &'p Vec<(String, Option<Nodes>)>)
    -> (r: Vec<(String, Option<&'p Nodes>)>)
    ensures pview(r@) == oview(owned@),
{
    let mut out: Vec<(String, Option<&'p Nodes>)> = Vec::new();
    proof { assert(pview(out@) =~= Seq::<(Seq<char>, Option<SNodes>)>::empty()); }
    let mut k = 0;
    while k < owned.len()
        invariant
            k <= owned@.len(),
            out@.len() == k,
            forall|m: int| 0 <= m < k ==> pview(out@)[m] == oview(owned@)[m],
        decreases owned@.len() - k,
    {
        let name = crate::block::string_of_vec(&chars_of(owned[k].0.as_str()));
        let tree: Option<&'p Nodes> = match &owned[k].1 {
            Some(n) => Some(n),
            None => None,
        };
        out.push((name, tree));
        proof {
            assert(forall|m: int| 0 <= m < k + 1 ==> pview(out@)[m] == oview(owned@)[m]);
        }
        k += 1;
    }
    proof { assert(pview(out@) =~= oview(owned@)); }
    out
}

/// Render a parsed template against the data `data`.
///
/// Data that is not an object, or that holds a number that is not a safe
/// integer, is a type error (spec 3.2, 6), reported before anything is
/// evaluated.
pub fn render_prepared(
    nodes: &Nodes,
    data: &Value,
    prepared: &Vec<(String, Option<&Nodes>)>,
) -> (r: Result<String, Error>)
    ensures
        !root_ok(*data) ==> r == Err::<String, Error>(Error::Type),
        root_ok(*data) ==> match r {
            Ok(s) => eval_nodes(start_env(root_of(*data), pview(prepared@)), view_nodes(*nodes))
                == Ok::<Seq<char>, Error>(s@),
            Err(e) => eval_nodes(start_env(root_of(*data), pview(prepared@)), view_nodes(*nodes))
                == Err::<Seq<char>, Error>(e),
        },
{
    if !check_root(data) {
        return Err(Error::Type);
    }
    match data {
        Value::Obj(root) => render(root, prepared, nodes),
        _ => Err(Error::Type),
    }
}

/// Read and render a template against the data `data`.
///
/// The order is the language's (spec 6): a template that does not read is
/// reported first, then data that is not an object or holds a number that is
/// not a safe integer (`Type`), then the evaluation. The result is exactly
/// what the specification says.
pub fn render_source(
    src: &str,
    data: &Value,
    partials: &Vec<(String, String)>,
) -> (r: Result<String, Error>)
    ensures
        match parse_source(src@) {
            Err(pe) => r == Err::<String, Error>(pe),
            Ok(n) => if !root_ok(*data) {
                r == Err::<String, Error>(Error::Type)
            } else {
                match r {
                    Ok(s) => eval_nodes(
                        start_env(root_of(*data), pparse_seq(srcview(partials@))),
                        n,
                    ) == Ok::<Seq<char>, Error>(s@),
                    Err(e) => eval_nodes(
                        start_env(root_of(*data), pparse_seq(srcview(partials@))),
                        n,
                    ) == Err::<Seq<char>, Error>(e),
                }
            },
        },
{
    let cs = chars_of(src);
    let nodes = match parse_chars(&cs) {
        Err(e) => return Err(e),
        Ok(nodes) => nodes,
    };
    let owned = prepare_partials(partials);
    let prepared = borrow_partials(&owned);
    render_prepared(&nodes, data, &prepared)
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

/// Decode UTF-8 with the standard library.
///
/// **Trusted.** The body is `core::str::from_utf8`; the specification says
/// that it accepts exactly the byte sequences RFC 3629 allows (vstd's
/// `valid_utf8`: no overlong forms, no surrogates, nothing above U+10FFFF,
/// no truncated sequence) and returns their characters. That is what the
/// standard library documents and tests; it is not proved here.
#[verifier::external_body]
pub fn decode_exec(bytes: &[u8]) -> (r: Option<&str>)
    ensures
        (r is Some) == valid_utf8(bytes@),
        r is Some ==> r->Some_0@ == decode_utf8(bytes@),
{
    core::str::from_utf8(bytes).ok()
}

/// `{[`, the text of a partial that is not valid UTF-8.
fn unreadable_partial() -> (s: String)
    ensures s@ == seq!['{', '['],
{
    let mut s = String::new();
    s.push('{');
    s.push('[');
    s
}

/// Render a template given as bytes, with partials given as bytes.
///
/// A template that is not valid UTF-8 is a syntax error, whatever the data
/// and the partials are. Otherwise the result is the one `render_source`
/// gives, with each partial read by `partial_text`.
pub fn render_bytes(
    src: &[u8],
    data: &Value,
    partials: &Vec<(String, Vec<u8>)>,
) -> (r: Result<String, Error>)
    ensures
        !valid_utf8(src@) ==> r == Err::<String, Error>(Error::Parse),
        valid_utf8(src@) ==> match parse_source(decode_utf8(src@)) {
            Err(pe) => r == Err::<String, Error>(pe),
            Ok(n) => if !root_ok(*data) {
                r == Err::<String, Error>(Error::Type)
            } else {
                match r {
                    Ok(s) => eval_nodes(byte_env(root_of(*data), partials@), n)
                        == Ok::<Seq<char>, Error>(s@),
                    Err(e) => eval_nodes(byte_env(root_of(*data), partials@), n)
                        == Err::<Seq<char>, Error>(e),
                }
            },
        },
{
    let text = match decode_exec(src) {
        Some(t) => t,
        None => return Err(Error::Parse),
    };
    let mut texts: Vec<(String, String)> = Vec::new();
    proof { assert(srcview(texts@) =~= Seq::<(Seq<char>, Seq<char>)>::empty()); }
    let mut k = 0;
    while k < partials.len()
        invariant
            k <= partials@.len(),
            srcview(texts@) == pbview(partials@.subrange(0, k as int)),
        decreases partials@.len() - k,
    {
        let name = crate::block::string_of_vec(&chars_of(partials[k].0.as_str()));
        let body = match decode_exec(partials[k].1.as_slice()) {
            Some(t) => crate::block::string_of_vec(&chars_of(t)),
            None => unreadable_partial(),
        };
        let ghost before = srcview(texts@);
        texts.push((name, body));
        proof {
            assert(partials@.subrange(0, k as int + 1) =~= partials@.subrange(0, k as int).push(partials@[k as int]));
            assert(srcview(texts@) =~= before.push((partials@[k as int].0@, partial_text(partials@[k as int].1@))));
            assert(pbview(partials@.subrange(0, k as int + 1))
                =~= pbview(partials@.subrange(0, k as int)).push((partials@[k as int].0@, partial_text(partials@[k as int].1@))));
        }
        k += 1;
    }
    proof {
        assert(partials@.subrange(0, partials@.len() as int) =~= partials@);
        assert(srcview(texts@) =~= pbview(partials@));
        assert(byte_env(root_of(*data), partials@)
            == start_env(root_of(*data), pparse_seq(srcview(texts@))));
    }
    render_source(text, data, &texts)
}

/// The environment a render of byte-given partials starts in.
pub open spec fn byte_env<'a>(root: Seq<(&'a str, Value<'a>)>, partials: Seq<(String, Vec<u8>)>) -> Env<'a> {
    start_env(root, pparse_seq(pbview(partials)))
}

} // verus!
