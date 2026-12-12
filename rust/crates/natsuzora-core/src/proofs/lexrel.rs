//! The lexer meets the Lean relation (`Spec/Lex.lean`, `tokenize_correct`).
//!
//! `lex.rs` is a port of the Lean *function* `lex`; the Lean specification
//! is a *relation*: a list of tokens is well formed (`WFToks`) and the
//! source is those tokens written back (`unlex`). Here the relation is
//! ported, and proved of what the lexer gives: every token list it returns
//! is well formed and `unlex` writes it back to the source. (That no other
//! token list would do, and that the lexer fails only where none does, is the
//! other half of Lean's `tokenize_iff`, not proved here.)

#[cfg(verus_only)]
use crate::lex::*;
#[cfg(verus_only)]
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// `encText`: text as the source writes it: `{[` is the delimiter escape `{[{]}`.
pub open spec fn enc_text(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s.len() >= 2 && s[0] == '{' && s[1] == '[' {
        seq!['{', '[', '{', ']', '}'] + enc_text(s.skip(2))
    } else {
        seq![s[0]] + enc_text(s.skip(1))
    }
}

/// `tagBody`: the left trim mark, the inside, the right trim mark.
pub open spec fn tag_body(l: bool, r: bool, inner: Seq<char>) -> Seq<char> {
    (if l { seq!['-'] } else { Seq::empty() }) + inner + (if r { seq!['-'] } else { Seq::empty() })
}

/// `unlexTok`.
pub open spec fn unlex_tok(t: STok) -> Seq<char> {
    match t {
        STok::Text(s) => enc_text(s),
        STok::Tag(l, r, inner) => seq!['{', '['] + tag_body(l, r, inner) + seq![']', '}'],
    }
}

/// `unlex`: the tokens written back, in order.
pub open spec fn unlex(ts: Seq<STok>) -> Seq<char>
    decreases ts.len(),
{
    if ts.len() == 0 { Seq::empty() } else { unlex(ts.drop_last()) + unlex_tok(ts[ts.len() - 1]) }
}

/// `NoClose`: the body has no `]}`.
pub open spec fn no_close(body: Seq<char>) -> bool {
    forall|m: int| 0 <= m && m + 1 < body.len() ==> !(#[trigger] body[m] == ']' && body[m + 1] == '}')
}

/// `DashLeft`: a `-` at the start is the left trim mark.
pub open spec fn dash_left(body: Seq<char>, l: bool, b1: Seq<char>) -> bool {
    if l {
        body.len() > 0 && body[0] == '-' && b1 == body.skip(1)
    } else {
        !(body.len() > 0 && body[0] == '-') && b1 == body
    }
}

/// `DashRight`: a `-` at the end is the right trim mark.
pub open spec fn dash_right(b1: Seq<char>, r: bool, inner: Seq<char>) -> bool {
    if r {
        b1.len() > 0 && b1[b1.len() - 1] == '-' && inner == b1.drop_last()
    } else {
        !(b1.len() > 0 && b1[b1.len() - 1] == '-') && inner == b1
    }
}

/// `SplitSpec`.
pub open spec fn split_spec(body: Seq<char>, l: bool, r: bool, inner: Seq<char>) -> bool {
    exists|b1: Seq<char>| dash_left(body, l, b1) && dash_right(b1, r, inner)
}

/// `TokOk`.
pub open spec fn tok_ok(t: STok) -> bool {
    match t {
        STok::Text(s) => s.len() > 0,
        STok::Tag(l, r, inner) => {
            let body = tag_body(l, r, inner);
            no_close(body) && split_spec(body, l, r, inner) && body != seq!['{']
        },
    }
}

/// `WFToks`: every token is fine, and two texts are never next to each other.
pub open spec fn wf_toks(ts: Seq<STok>) -> bool {
    forall|k: int| 0 <= k < ts.len() ==> tok_ok(#[trigger] ts[k])
        && (k + 1 < ts.len() ==> !(ts[k] is Text && ts[k + 1] is Text))
}

// ---------------------------------------------------------------- lemmas

pub proof fn lemma_unlex_push(ts: Seq<STok>, t: STok)
    ensures unlex(ts.push(t)) == unlex(ts) + unlex_tok(t),
{
    assert(ts.push(t).drop_last() =~= ts);
    reveal_with_fuel(unlex, 2);
}

/// Writing two texts one after the other is writing each, unless a `{` ends
/// the first and a `[` starts the second (they would be a `{[`).
pub proof fn lemma_enc_concat(a: Seq<char>, b: Seq<char>)
    requires !(a.len() > 0 && a[a.len() - 1] == '{' && b.len() > 0 && b[0] == '['),
    ensures enc_text(a + b) == enc_text(a) + enc_text(b),
    decreases a.len(),
{
    reveal_with_fuel(enc_text, 2);
    if a.len() == 0 {
        assert(a + b =~= b);
    } else if a.len() >= 2 && a[0] == '{' && a[1] == '[' {
        let rest = a.skip(2);
        assert((a + b).skip(2) =~= rest + b);
        assert((a + b)[0] == '{' && (a + b)[1] == '[');
        lemma_enc_concat(rest, b);
        assert(enc_text(a) =~= seq!['{', '[', '{', ']', '}'] + enc_text(rest));
    } else if a.len() == 1 {
        // `a` is one character; the second of `a + b` is `b`'s first, not a `[`
        // if `a` is a `{`.
        assert((a + b).skip(1) =~= b);
        if b.len() > 0 {
            assert((a + b)[1] == b[0]);
        }
        assert(enc_text(a) =~= seq![a[0]]);
        assert(a.skip(1) =~= Seq::<char>::empty());
    } else {
        let rest = a.skip(1);
        assert((a + b).skip(1) =~= rest + b);
        assert(!(a[0] == '{' && a[1] == '['));
        assert((a + b)[0] == a[0] && (a + b)[1] == a[1]);
        lemma_enc_concat(rest, b);
    }
}

/// `splitTrim` is what `SplitSpec` says, and writing the body back gives the body.
pub proof fn lemma_split_trim_sound(body: Seq<char>)
    ensures
        split_spec(body, split_trim(body).0, split_trim(body).1, split_trim(body).2),
        tag_body(split_trim(body).0, split_trim(body).1, split_trim(body).2) == body,
{
    let (l, r, inner) = split_trim(body);
    let b1 = if l { body.subrange(1, body.len() as int) } else { body };
    assert(dash_left(body, l, b1));
    assert(dash_right(b1, r, inner));
    assert(split_spec(body, l, r, inner));
    assert(tag_body(l, r, inner) =~= body);
}

/// The `]}` found is the first one: nothing before it closes.
pub proof fn lemma_find_close_first(cs: Seq<char>, i: int, j: int)
    requires 0 <= i, find_close(cs, i) == Some(j),
    ensures
        i <= j, j + 1 < cs.len(), cs[j] == ']', cs[j + 1] == '}',
        forall|m: int| i <= m < j ==> !(#[trigger] cs[m] == ']' && cs[m + 1] == '}'),
    decreases cs.len() - i,
{
    if i + 1 < cs.len() && !(cs[i] == ']' && cs[i + 1] == '}') {
        lemma_find_close_first(cs, i + 1, j);
    }
}

/// The state the lexer is in, and what it must keep true: what it has read
/// is the source up to `i`, with the pending text written back; two texts are
/// never adjacent; a `{` that ends the pending text is not followed by a `[`.
pub open spec fn lex_state_ok(cs: Seq<char>, i: int, acc: Seq<char>, out: Seq<STok>) -> bool {
    0 <= i <= cs.len()
        && unlex(out) + enc_text(acc) + cs.skip(i) == cs
        && wf_toks(out)
        && (out.len() == 0 || out[out.len() - 1] is Tag)
        && (acc.len() > 0 && acc[acc.len() - 1] == '{' ==> i >= cs.len() || cs[i] != '[')
}

/// `flush` writes back the pending text.
pub proof fn lemma_flush(acc: Seq<char>, out: Seq<STok>)
    ensures unlex(flush(acc, out)) == unlex(out) + enc_text(acc),
{
    if acc.len() == 0 {
        reveal_with_fuel(enc_text, 2);
        assert(unlex(out) + enc_text(acc) =~= unlex(out));
    } else {
        lemma_unlex_push(out, STok::Text(acc));
    }
}

/// The end of the source: the pending text, if any, is the last token.
pub proof fn lemma_step_end(cs: Seq<char>, i: int, acc: Seq<char>, out: Seq<STok>)
    requires lex_state_ok(cs, i, acc, out), i >= cs.len(),
    ensures wf_toks(flush(acc, out)), unlex(flush(acc, out)) == cs,
{
    lemma_flush(acc, out);
    assert(cs.skip(i) =~= Seq::<char>::empty());
    if acc.len() > 0 {
        let ts = out.push(STok::Text(acc));
        assert(forall|k: int| 0 <= k < ts.len() ==> tok_ok(#[trigger] ts[k])
            && (k + 1 < ts.len() ==> !(ts[k] is Text && ts[k + 1] is Text)));
    }
    assert(unlex(out) + enc_text(acc) =~= cs);
}

/// A `{[{]}`: a `{[` joins the pending text.
pub proof fn lemma_step_escape(cs: Seq<char>, i: int, acc: Seq<char>, out: Seq<STok>)
    requires lex_state_ok(cs, i, acc, out), i < cs.len(), is_escape(cs, i),
    ensures lex_state_ok(cs, i + 5, acc.push('{').push('['), out),
{
    let acc2 = acc.push('{').push('[');
    assert(acc2 =~= acc + seq!['{', '[']);
    lemma_enc_concat(acc, seq!['{', '[']);
    reveal_with_fuel(enc_text, 3);
    assert(enc_text(seq!['{', '[']) =~= seq!['{', '[', '{', ']', '}']);
    assert(cs.skip(i) =~= cs.subrange(i, i + 5) + cs.skip(i + 5));
    assert(cs.subrange(i, i + 5) =~= seq!['{', '[', '{', ']', '}']);
    assert(unlex(out) + enc_text(acc2) + cs.skip(i + 5) =~= unlex(out) + enc_text(acc) + cs.skip(i));
}

/// A token added at the end keeps the list well formed if it is fine and is not
/// a text next to a text.
pub proof fn lemma_wf_push(out: Seq<STok>, t: STok)
    requires
        wf_toks(out),
        tok_ok(t),
        out.len() == 0 || !(out[out.len() - 1] is Text && t is Text),
    ensures wf_toks(out.push(t)),
{
    let ts = out.push(t);
    assert(forall|k: int| 0 <= k < ts.len() ==> tok_ok(#[trigger] ts[k])
        && (k + 1 < ts.len() ==> !(ts[k] is Text && ts[k + 1] is Text)));
}

/// The pending text, flushed, keeps the list well formed (it follows a tag or nothing).
pub proof fn lemma_wf_flush(acc: Seq<char>, out: Seq<STok>)
    requires wf_toks(out), out.len() == 0 || out[out.len() - 1] is Tag,
    ensures wf_toks(flush(acc, out)),
        flush(acc, out).len() == 0 || flush(acc, out)[flush(acc, out).len() - 1] is Text
            || flush(acc, out)[flush(acc, out).len() - 1] is Tag,
        flush(acc, out).len() == 0 || !(flush(acc, out)[flush(acc, out).len() - 1] is Text) || acc.len() > 0,
{
    if acc.len() > 0 {
        lemma_wf_push(out, STok::Text(acc));
    }
}

/// The tag read between `{[` and the first `]}` is fine.
pub proof fn lemma_tag_ok(cs: Seq<char>, i: int, j: int)
    requires
        0 <= i, i + 2 <= j, find_close(cs, i + 2) == Some(j), !is_escape(cs, i), is_open(cs, i),
        i + 2 <= cs.len(),
    ensures
        ({
            let (l, r, inner) = split_trim(cs.subrange(i + 2, j));
            tok_ok(STok::Tag(l, r, inner))
        }),
{
    lemma_find_close_first(cs, i + 2, j);
    let body = cs.subrange(i + 2, j);
    let (l, r, inner) = split_trim(body);
    lemma_split_trim_sound(body);
    // `body` has no `]}`: it is before the first one.
    assert(no_close(body)) by {
        assert forall|m: int| 0 <= m && m + 1 < body.len() implies !(#[trigger] body[m] == ']' && body[m + 1] == '}') by {
            assert(body[m] == cs[i + 2 + m]);
            assert(body[m + 1] == cs[i + 3 + m]);
        }
    }
    // It is not `{`: `{[{]}` is the escape.
    assert(body != seq!['{']) by {
        if body == seq!['{'] {
            assert(j == i + 3);
            assert(cs[i + 2] == '{');
            assert(cs[j] == ']' && cs[j + 1] == '}');
            assert(cs[i] == '{' && cs[i + 1] == '[');
            assert(cs[i + 3] == ']' && cs[i + 4] == '}');
            assert(is_escape(cs, i));
        }
    }
}

/// The source from `i` to the end of the tag is the tag written back.
pub proof fn lemma_tag_text(cs: Seq<char>, i: int, j: int)
    requires 0 <= i, i + 2 <= j, j + 2 <= cs.len(), is_open(cs, i), cs[j] == ']', cs[j + 1] == '}',
    ensures
        ({
            let (l, r, inner) = split_trim(cs.subrange(i + 2, j));
            cs.subrange(i, j + 2) == unlex_tok(STok::Tag(l, r, inner))
        }),
{
    let body = cs.subrange(i + 2, j);
    lemma_split_trim_sound(body);
    assert(cs.subrange(i, j + 2) =~= seq!['{', '['] + body + seq![']', '}']);
}

/// A tag: the pending text is flushed, and the tag follows it.
pub proof fn lemma_step_open(cs: Seq<char>, i: int, acc: Seq<char>, out: Seq<STok>, j: int)
    requires
        lex_state_ok(cs, i, acc, out),
        i < cs.len(),
        !is_escape(cs, i),
        is_open(cs, i),
        find_close(cs, i + 2) == Some(j),
    ensures
        ({
            let (l, r, inner) = split_trim(cs.subrange(i + 2, j));
            lex_state_ok(cs, j + 2, Seq::empty(), flush(acc, out).push(STok::Tag(l, r, inner)))
        }),
{
    lemma_find_close(cs, i + 2);
    lemma_find_close_first(cs, i + 2, j);
    let (l, r, inner) = split_trim(cs.subrange(i + 2, j));
    let t = STok::Tag(l, r, inner);
    let flushed = flush(acc, out);
    lemma_flush(acc, out);
    lemma_wf_flush(acc, out);
    lemma_tag_ok(cs, i, j);
    lemma_tag_text(cs, i, j);
    lemma_wf_push(flushed, t);
    lemma_unlex_push(flushed, t);
    let a = unlex(out);
    let b = enc_text(acc);
    let c = cs.subrange(i, j + 2);
    let d = cs.skip(j + 2);
    assert(cs.skip(i) =~= c + d);
    reveal_with_fuel(enc_text, 2);
    assert(enc_text(Seq::<char>::empty()) =~= Seq::<char>::empty());
    assert(unlex(flushed.push(t)) == a + b + c);
    assert((a + b + c) + Seq::<char>::empty() + d =~= (a + b) + (c + d));
}

/// A character of the text.
#[verifier::rlimit(30)]
pub proof fn lemma_step_plain(cs: Seq<char>, i: int, acc: Seq<char>, out: Seq<STok>)
    requires
        lex_state_ok(cs, i, acc, out),
        i < cs.len(),
        !is_escape(cs, i),
        !is_open(cs, i),
    ensures lex_state_ok(cs, i + 1, acc.push(cs[i]), out),
{
    let c = cs[i];
    let acc2 = acc.push(c);
    assert(acc2 =~= acc + seq![c]);
    lemma_enc_concat(acc, seq![c]);
    reveal_with_fuel(enc_text, 2);
    assert(enc_text(seq![c]) =~= seq![c]);
    assert(cs.skip(i) =~= seq![c] + cs.skip(i + 1));
    assert(unlex(out) + enc_text(acc2) + cs.skip(i + 1) =~= unlex(out) + enc_text(acc) + cs.skip(i));
    if c == '{' {
        assert(!is_open(cs, i));
    }
}

/// What the lexer gives is well formed and writes back to the source.
pub proof fn lemma_lex_sound(cs: Seq<char>, i: int, acc: Seq<char>, out: Seq<STok>, toks: Seq<STok>)
    requires
        lex_state_ok(cs, i, acc, out),
        lex_from(cs, i, acc, out) == Ok::<Seq<STok>, Error>(toks),
    ensures wf_toks(toks) && unlex(toks) == cs,
    decreases cs.len() - i,
{
    reveal_with_fuel(lex_from, 2);
    if i >= cs.len() {
        lemma_step_end(cs, i, acc, out);
    } else if is_escape(cs, i) {
        lemma_step_escape(cs, i, acc, out);
        lemma_lex_sound(cs, i + 5, acc.push('{').push('['), out, toks);
    } else if is_open(cs, i) {
        let j = find_close(cs, i + 2)->Some_0;
        lemma_step_open(cs, i, acc, out, j);
        let (l, r, inner) = split_trim(cs.subrange(i + 2, j));
        lemma_find_close(cs, i + 2);
        lemma_lex_sound(cs, j + 2, Seq::empty(), flush(acc, out).push(STok::Tag(l, r, inner)), toks);
    } else {
        lemma_step_plain(cs, i, acc, out);
        lemma_lex_sound(cs, i + 1, acc.push(cs[i]), out, toks);
    }
}

/// The lexer's output is well formed and writes back to the source: the
/// soundness half of Lean's `tokenize_correct`.
pub proof fn lex_sound(cs: Seq<char>, toks: Seq<STok>)
    requires lex(cs) == Ok::<Seq<STok>, Error>(toks),
    ensures wf_toks(toks), unlex(toks) == cs,
{
    reveal_with_fuel(enc_text, 2);
    assert(unlex(Seq::<STok>::empty()) =~= Seq::<char>::empty()) by {
        reveal_with_fuel(unlex, 2);
    }
    assert(cs.skip(0) =~= cs);
    assert(Seq::<char>::empty() + enc_text(Seq::<char>::empty()) + cs =~= cs);
    lemma_lex_sound(cs, 0, Seq::empty(), Seq::empty(), toks);
}

} // verus!
