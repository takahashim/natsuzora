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
#[cfg(verus_only)]
use crate::html::SHtml;
#[cfg(verus_only)]
use crate::partials::*;
use crate::types::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::{decode_utf8, valid_utf8};

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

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
    -> (r: Vec<(&'p str, Option<&'p Nodes>)>)
    ensures pview(r@) == oview(owned@),
{
    let mut out: Vec<(&'p str, Option<&'p Nodes>)> = Vec::new();
    proof { assert(pview(out@) =~= Seq::<(Seq<char>, Option<SNodes>)>::empty()); }
    let mut k = 0;
    while k < owned.len()
        invariant
            k <= owned@.len(),
            out@.len() == k,
            forall|m: int| 0 <= m < k ==> pview(out@)[m] == oview(owned@)[m],
        decreases owned@.len() - k,
    {
        let name: &'p str = owned[k].0.as_str();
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
/// evaluated. For an error that comes from the evaluation, where it happened
/// is recorded too (`Failed::at`).
pub fn render_prepared_detailed<'a>(
    nodes: &'a Nodes,
    data: &'a Value<'a>,
    prepared: &Vec<(&'a str, Option<&'a Nodes>)>,
) -> (r: Result<String, Failed<'a>>)
    ensures
        !root_ok(*data) ==> r is Err && r->Err_0.kind == Error::Type,
        root_ok(*data) ==> match r {
            Ok(s) => eval_nodes(start_env(root_of(*data), pview(prepared@)), SHtml::Data, view_nodes(*nodes))
                == Ok::<Seq<char>, Error>(s@),
            Err(f) => eval_nodes(start_env(root_of(*data), pview(prepared@)), SHtml::Data, view_nodes(*nodes))
                == Err::<Seq<char>, Error>(f.kind),
        },
{
    if !check_root(data) {
        return Err(Failed { kind: Error::Type, at: None });
    }
    match data {
        Value::Obj(root) => render_detailed(root, prepared, nodes),
        _ => Err(Failed { kind: Error::Type, at: None }),
    }
}

/// `render_prepared_detailed`, without where an error happened.
pub fn render_prepared(
    nodes: &Nodes,
    data: &Value,
    prepared: &Vec<(&str, Option<&Nodes>)>,
) -> (r: Result<String, Error>)
    ensures
        !root_ok(*data) ==> r == Err::<String, Error>(Error::Type),
        root_ok(*data) ==> match r {
            Ok(s) => eval_nodes(start_env(root_of(*data), pview(prepared@)), SHtml::Data, view_nodes(*nodes))
                == Ok::<Seq<char>, Error>(s@),
            Err(e) => eval_nodes(start_env(root_of(*data), pview(prepared@)), SHtml::Data, view_nodes(*nodes))
                == Err::<Seq<char>, Error>(e),
        },
{
    match render_prepared_detailed(nodes, data, prepared) {
        Ok(s) => Ok(s),
        Err(f) => Err(f.kind),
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
                        SHtml::Data,
                        n,
                    ) == Ok::<Seq<char>, Error>(s@),
                    Err(e) => eval_nodes(
                        start_env(root_of(*data), pparse_seq(srcview(partials@))),
                        SHtml::Data,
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
                    Ok(s) => eval_nodes(byte_env(root_of(*data), partials@), SHtml::Data, n)
                        == Ok::<Seq<char>, Error>(s@),
                    Err(e) => eval_nodes(byte_env(root_of(*data), partials@), SHtml::Data, n)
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

} // verus!
