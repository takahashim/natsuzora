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
use crate::html::*;
use crate::parse::*;
#[cfg(verus_only)]
use crate::partials::*;
use crate::types::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::{decode_utf8, valid_utf8};

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// A partial the code owns: its name, and if it parses, its body with its
/// annotations if the body is a partial in context (`partialOk`).
pub type OwnedPartial = (String, Option<(Nodes, Option<Vec<Ann>>)>);

/// The annotations the owned partials carry are their analysis's.
pub open spec fn owned_ok(p: SPolicy, ps: Seq<OwnedPartial>) -> bool {
    forall|k: int| 0 <= k < ps.len() ==> match (#[trigger] ps[k]).1 {
        Some(n) => (n.1 is Some) == partial_ok(p, view_nodes(n.0))
            && (n.1 is Some ==> ann_list_ok(p, SHtml::Data, view_nodes(n.0), n.1->Some_0@, 0)),
        None => true,
    }
}

/// Parse and analyze the partials once. Whether a partial reads, and whether
/// it is a partial in context, is known to every `include` of it, which
/// reports the error when it is not.
pub fn prepare_partials(partials: &Vec<(String, String)>, policy: &Policy) -> (r: Vec<OwnedPartial>)
    ensures
        oview(r@) == pparse_seq(srcview(partials@)),
        owned_ok(policy_view(*policy), r@),
{
    let ghost pv = policy_view(*policy);
    let mut out: Vec<OwnedPartial> = Vec::new();
    proof { assert(oview(out@) =~= Seq::<(Seq<char>, Option<SNodes>)>::empty()); }
    let mut k = 0;
    while k < partials.len()
        invariant
            k <= partials@.len(),
            pv == policy_view(*policy),
            oview(out@) == pparse_seq(srcview(partials@.subrange(0, k as int))),
            owned_ok(pv, out@),
        decreases partials@.len() - k,
    {
        let name = crate::block::string_of_vec(&chars_of(partials[k].0.as_str()));
        let tree = match parse_chars(&chars_of(partials[k].1.as_str())) {
            Ok(n) => {
                let anns = analyze_partial(policy, &n);
                Some((n, anns))
            }
            Err(_) => None,
        };
        let ghost before = oview(out@);
        let ghost vtree = match &tree {
            Some(n) => Some(view_nodes(n.0)),
            None => None,
        };
        let ghost old_out = out@;
        out.push((name, tree));
        proof {
            let sub1 = partials@.subrange(0, k as int + 1);
            let sub0 = partials@.subrange(0, k as int);
            assert(sub1 =~= sub0.push(partials@[k as int]));
            assert(oview(out@) =~= before.push((partials@[k as int].0@, vtree)));
            assert(pparse_seq(srcview(sub1))
                =~= pparse_seq(srcview(sub0)).push((partials@[k as int].0@, vtree)));
            assert forall|m: int| 0 <= m < out@.len() implies match (#[trigger] out@[m]).1 {
                Some(n) => (n.1 is Some) == partial_ok(pv, view_nodes(n.0))
                    && (n.1 is Some ==> ann_list_ok(pv, SHtml::Data, view_nodes(n.0), n.1->Some_0@, 0)),
                None => true,
            } by {
                if m < old_out.len() {
                    assert(out@[m] == old_out[m]);
                }
            }
        }
        k += 1;
    }
    proof { assert(partials@.subrange(0, partials@.len() as int) =~= partials@); }
    out
}

/// The prepared partials as borrowed trees, for `render_prepared`.
pub fn borrow_partials<'p>(_policy: &Policy, owned: &'p Vec<OwnedPartial>) -> (r: Vec<PartialRef<'p>>)
    requires owned_ok(policy_view(*_policy), owned@),
    ensures pview(r@) == oview(owned@), partials_ok(policy_view(*_policy), r@),
{
    let ghost pv = policy_view(*_policy);
    let mut out: Vec<PartialRef<'p>> = Vec::new();
    proof { assert(pview(out@) =~= Seq::<(Seq<char>, Option<SNodes>)>::empty()); }
    let mut k = 0;
    while k < owned.len()
        invariant
            k <= owned@.len(),
            owned_ok(pv, owned@),
            out@.len() == k,
            forall|m: int| 0 <= m < k ==> pview(out@)[m] == oview(owned@)[m],
            forall|m: int| 0 <= m < k ==> match (#[trigger] out@[m]).1 {
                Some(n) => match owned@[m].1 {
                    Some(o) => *n.0 == o.0 && match n.1 {
                        Some(a) => o.1 is Some && *a == o.1->Some_0,
                        None => o.1 is None,
                    },
                    None => false,
                },
                None => owned@[m].1 is None,
            },
        decreases owned@.len() - k,
    {
        let name: &'p str = owned[k].0.as_str();
        let tree: Option<(&'p Nodes, Option<&'p Vec<Ann>>)> = match &owned[k].1 {
            Some((n, a)) => Some((n, match a {
                Some(a) => Some(a),
                None => None,
            })),
            None => None,
        };
        out.push((name, tree));
        proof {
            assert(forall|m: int| 0 <= m < k + 1 ==> pview(out@)[m] == oview(owned@)[m]);
        }
        k += 1;
    }
    proof {
        assert(pview(out@) =~= oview(owned@));
        assert forall|m: int| 0 <= m < out@.len() implies match (#[trigger] out@[m]).1 {
            Some(n) => (n.1 is Some) == partial_ok(pv, view_nodes(*n.0))
                && (n.1 is Some ==> ann_list_ok(pv, SHtml::Data, view_nodes(*n.0), n.1->Some_0@, 0)),
            None => true,
        } by {
            let _ = owned@[m];
        }
    }
    out
}

/// Analyze a parsed template (spec 4.7): its annotations, or a context error.
pub fn analyze_template(policy: &Policy, nodes: &Nodes) -> (r: Result<Vec<Ann>, Error>)
    ensures
        match r {
            Ok(a) => analyze_nodes(policy_view(*policy), SHtml::Data, view_nodes(*nodes)) is Some
                && ann_list_ok(policy_view(*policy), SHtml::Data, view_nodes(*nodes), a@, 0),
            Err(e) => e == Error::Context && analyze_nodes(policy_view(*policy), SHtml::Data, view_nodes(*nodes)) is None,
        },
{
    match analyze_list(policy, Html::Data, nodes) {
        Some((_, a)) => Ok(a),
        None => Err(Error::Context),
    }
}

/// Render a parsed and analyzed template (`anns`) against the data `data`.
///
/// Data that is not an object, or that holds a number that is not a safe
/// integer, is a type error (spec 3.2, 6), reported before anything is
/// evaluated. For an error that comes from the evaluation, where it happened
/// is recorded too (`Failed::at`).
pub fn render_prepared_detailed<'a>(
    nodes: &'a Nodes,
    anns: &'a Vec<Ann>,
    data: &'a Value<'a>,
    prepared: &Vec<PartialRef<'a>>,
    policy: &Policy,
) -> (r: Result<String, Failed<'a>>)
    requires
        partials_ok(policy_view(*policy), prepared@),
        ann_list_ok(policy_view(*policy), SHtml::Data, view_nodes(*nodes), anns@, 0),
    ensures
        !root_ok(*data) ==> r is Err && r->Err_0.kind == Error::Type,
        root_ok(*data) ==> match r {
            Ok(s) => eval_nodes(start_env(root_of(*data), pview(prepared@), policy_view(*policy)), SHtml::Data, view_nodes(*nodes))
                == Ok::<Seq<char>, Error>(s@),
            Err(f) => eval_nodes(start_env(root_of(*data), pview(prepared@), policy_view(*policy)), SHtml::Data, view_nodes(*nodes))
                == Err::<Seq<char>, Error>(f.kind),
        },
{
    if !check_root(data) {
        return Err(Failed { kind: Error::Type, at: None });
    }
    match data {
        Value::Obj(root) => render_detailed(root, prepared, policy, nodes, anns),
        _ => Err(Failed { kind: Error::Type, at: None }),
    }
}

/// `render_prepared_detailed`, without where an error happened.
pub fn render_prepared<'a>(
    nodes: &'a Nodes,
    anns: &'a Vec<Ann>,
    data: &'a Value<'a>,
    prepared: &Vec<PartialRef<'a>>,
    policy: &Policy,
) -> (r: Result<String, Error>)
    requires
        partials_ok(policy_view(*policy), prepared@),
        ann_list_ok(policy_view(*policy), SHtml::Data, view_nodes(*nodes), anns@, 0),
    ensures
        !root_ok(*data) ==> r == Err::<String, Error>(Error::Type),
        root_ok(*data) ==> match r {
            Ok(s) => eval_nodes(start_env(root_of(*data), pview(prepared@), policy_view(*policy)), SHtml::Data, view_nodes(*nodes))
                == Ok::<Seq<char>, Error>(s@),
            Err(e) => eval_nodes(start_env(root_of(*data), pview(prepared@), policy_view(*policy)), SHtml::Data, view_nodes(*nodes))
                == Err::<Seq<char>, Error>(e),
        },
{
    match render_prepared_detailed(nodes, anns, data, prepared, policy) {
        Ok(s) => Ok(s),
        Err(f) => Err(f.kind),
    }
}

/// What `render_source` gives for a template that parses to `n` (spec 6):
/// a context error first, then data that is not an object or holds a number
/// that is not a safe integer (`Type`), then the evaluation.
pub open spec fn outcome_spec(
    n: SNodes,
    data: Value,
    env: Env,
    r: Result<String, Error>,
) -> bool {
    if analyze_nodes(env.policy, SHtml::Data, n) is None {
        r == Err::<String, Error>(Error::Context)
    } else if !root_ok(data) {
        r == Err::<String, Error>(Error::Type)
    } else {
        match r {
            Ok(s) => eval_nodes(env, SHtml::Data, n) == Ok::<Seq<char>, Error>(s@),
            Err(e) => eval_nodes(env, SHtml::Data, n) == Err::<Seq<char>, Error>(e),
        }
    }
}

/// Read and render a template against the data `data`.
///
/// The order is the language's (spec 6): a template that does not read is
/// reported first, then an interpolation where the output context forbids it
/// (`Context`), then data that is not an object or holds a number that is
/// not a safe integer (`Type`), then the evaluation. The result is exactly
/// what the specification says.
pub fn render_source(
    src: &str,
    data: &Value,
    partials: &Vec<(String, String)>,
    policy: &Policy,
) -> (r: Result<String, Error>)
    ensures
        match parse_source(src@) {
            Err(pe) => r == Err::<String, Error>(pe),
            Ok(n) => outcome_spec(n, *data, start_env(root_of(*data), pparse_seq(srcview(partials@)), policy_view(*policy)), r),
        },
{
    let cs = chars_of(src);
    let nodes = match parse_chars(&cs) {
        Err(e) => return Err(e),
        Ok(nodes) => nodes,
    };
    let anns = match analyze_template(policy, &nodes) {
        Ok(a) => a,
        Err(e) => return Err(e),
    };
    let owned = prepare_partials(partials, policy);
    let prepared = borrow_partials(policy, &owned);
    render_prepared(&nodes, &anns, data, &prepared, policy)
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
    policy: &Policy,
) -> (r: Result<String, Error>)
    ensures
        !valid_utf8(src@) ==> r == Err::<String, Error>(Error::Parse),
        valid_utf8(src@) ==> match parse_source(decode_utf8(src@)) {
            Err(pe) => r == Err::<String, Error>(pe),
            Ok(n) => outcome_spec(n, *data, byte_env(root_of(*data), partials@, policy_view(*policy)), r),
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
        assert(byte_env(root_of(*data), partials@, policy_view(*policy))
            == start_env(root_of(*data), pparse_seq(srcview(texts@)), policy_view(*policy)));
    }
    render_source(text, data, &texts, policy)
}

} // verus!
