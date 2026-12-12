//! Lexing (spec.md section 2): the source is split into text and tags.
//!
//! The specification is a port of `lex` / `scanTag` / `splitTrim` in
//! `formal/Natsuzora/Lexer.lean`, indexed instead of list-based. A tag
//! runs to the first `]}`; `{[{]}` is a literal `{[` in text; a leading
//! and a trailing `-` in a tag are the trim marks.

#[cfg(verus_only)]
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// A token: text, or a tag with its trim marks and its inner text.
/// The `usize` is where the token starts in the source: for text, its first
/// character; for a tag, its `{[`. It does not take part in the specification
/// (`view_tok` leaves it out); it is for locating errors and nodes.
pub enum Tok {
    Text(Vec<char>, usize),
    Tag(bool, bool, Vec<char>, usize),
}

pub ghost enum STok {
    Text(Seq<char>),
    Tag(bool, bool, Seq<char>),
}

pub open spec fn view_tok(t: Tok) -> STok {
    match t {
        Tok::Text(s, _) => STok::Text(s@),
        Tok::Tag(l, r, s, _) => STok::Tag(l, r, s@),
    }
}

pub open spec fn view_toks(ts: Seq<Tok>) -> Seq<STok> {
    Seq::new(ts.len(), |i: int| view_tok(ts[i]))
}

/// The index of the first `]}` at or after `i`.
pub open spec fn find_close(cs: Seq<char>, i: int) -> Option<int>
    decreases cs.len() - i,
{
    if i < 0 || i + 1 >= cs.len() {
        None
    } else if cs[i] == ']' && cs[i + 1] == '}' {
        Some(i)
    } else {
        find_close(cs, i + 1)
    }
}

pub proof fn lemma_find_close(cs: Seq<char>, i: int)
    requires 0 <= i, find_close(cs, i) is Some,
    ensures i <= find_close(cs, i)->Some_0, find_close(cs, i)->Some_0 + 2 <= cs.len(),
    decreases cs.len() - i,
{
    if i + 1 < cs.len() && !(cs[i] == ']' && cs[i + 1] == '}') {
        lemma_find_close(cs, i + 1);
    }
}

/// `splitTrim`: the trim marks of a tag body, and what is inside them.
pub open spec fn split_trim(body: Seq<char>) -> (bool, bool, Seq<char>) {
    let l = body.len() > 0 && body[0] == '-';
    let b1 = if l { body.subrange(1, body.len() as int) } else { body };
    let r = b1.len() > 0 && b1[b1.len() - 1] == '-';
    let inner = if r { b1.subrange(0, b1.len() - 1) } else { b1 };
    (l, r, inner)
}

pub open spec fn flush(acc: Seq<char>, out: Seq<STok>) -> Seq<STok> {
    if acc.len() == 0 { out } else { out.push(STok::Text(acc)) }
}

/// `{[{]}` at `i`: a literal `{[`.
pub open spec fn is_escape(cs: Seq<char>, i: int) -> bool {
    i >= 0 && i + 5 <= cs.len() && cs[i] == '{' && cs[i + 1] == '[' && cs[i + 2] == '{'
        && cs[i + 3] == ']' && cs[i + 4] == '}'
}

pub open spec fn is_open(cs: Seq<char>, i: int) -> bool {
    i >= 0 && i + 2 <= cs.len() && cs[i] == '{' && cs[i + 1] == '['
}

/// `lex`, from position `i`, with the pending text `acc` and the tokens so far.
pub open spec fn lex_from(cs: Seq<char>, i: int, acc: Seq<char>, out: Seq<STok>)
    -> Result<Seq<STok>, Error>
    decreases cs.len() - i,
{
    if i < 0 || i >= cs.len() {
        Ok(flush(acc, out))
    } else if is_escape(cs, i) {
        lex_from(cs, i + 5, acc.push('{').push('['), out)
    } else if is_open(cs, i) {
        match find_close(cs, i + 2) {
            None => Err(Error::Parse),
            Some(j) => {
                proof { lemma_find_close(cs, i + 2); }
                let (l, r, inner) = split_trim(cs.subrange(i + 2, j));
                lex_from(cs, j + 2, Seq::empty(), flush(acc, out).push(STok::Tag(l, r, inner)))
            },
        }
    } else {
        lex_from(cs, i + 1, acc.push(cs[i]), out)
    }
}

pub open spec fn lex(cs: Seq<char>) -> Result<Seq<STok>, Error> {
    lex_from(cs, 0, Seq::empty(), Seq::empty())
}

/// The characters `cs[a..b]`.
pub fn vec_of(cs: &Vec<char>, a: usize, b: usize) -> (s: Vec<char>)
    requires a <= b <= cs@.len(),
    ensures s@ == cs@.subrange(a as int, b as int),
{
    let mut s: Vec<char> = Vec::with_capacity(b - a);
    s.extend_from_slice(vstd::slice::slice_subrange(cs.as_slice(), a, b));
    proof {
        assert(s@ =~= cs@.subrange(a as int, b as int));
    }
    s
}

pub fn find_close_exec(cs: &Vec<char>, i: usize) -> (r: Option<usize>)
    requires i <= cs@.len(),
    ensures
        match r {
            Some(j) => find_close(cs@, i as int) == Some(j as int),
            None => find_close(cs@, i as int) is None,
        },
{
    let mut k = i;
    while k < cs.len() && k + 1 < cs.len()
        invariant
            i <= k <= cs@.len(),
            find_close(cs@, i as int) == find_close(cs@, k as int),
        decreases cs@.len() - k,
    {
        if cs[k] == ']' && cs[k + 1] == '}' {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// A run of characters that are not `{` is plain text: reading it one character
/// at a time ends where reading it at once does.
pub proof fn lemma_lex_run(cs: Seq<char>, i: int, j: int, acc: Seq<char>, out: Seq<STok>)
    requires
        0 <= i <= j <= cs.len(),
        forall|m: int| i <= m < j ==> cs[m] != '{',
    ensures
        lex_from(cs, i, acc, out) == lex_from(cs, j, acc + cs.subrange(i, j), out),
    decreases j - i,
{
    if i == j {
        assert(acc + cs.subrange(i, j) =~= acc);
    } else {
        reveal_with_fuel(lex_from, 2);
        lemma_lex_run(cs, i + 1, j, acc.push(cs[i]), out);
        assert(acc.push(cs[i]) + cs.subrange(i + 1, j) =~= acc + cs.subrange(i, j));
    }
}

/// On a failure the `usize` is where the unclosed `{[` is.
pub fn lex_exec(cs: &Vec<char>) -> (r: Result<Vec<Tok>, usize>)
    ensures
        match r {
            Ok(ts) => lex(cs@) == Ok::<Seq<STok>, Error>(view_toks(ts@)),
            Err(_) => lex(cs@) == Err::<Seq<STok>, Error>(Error::Parse),
        },
{
    let mut i = 0;
    let mut acc: Vec<char> = Vec::new();
    let mut acc_start = 0usize;
    let mut out: Vec<Tok> = Vec::new();
    proof { assert(view_toks(out@) =~= Seq::<STok>::empty()); }
    while i < cs.len()
        invariant
            i <= cs@.len(),
            lex_from(cs@, i as int, acc@, view_toks(out@)) == lex(cs@),
        decreases cs@.len() - i,
    {
        proof { reveal_with_fuel(lex_from, 2); }
        if cs.len() - i > 4 && cs[i] == '{' && cs[i + 1] == '[' && cs[i + 2] == '{'
            && cs[i + 3] == ']' && cs[i + 4] == '}'
        {
            if acc.len() == 0 {
                acc_start = i;
            }
            acc.push('{');
            acc.push('[');
            i += 5;
        } else if cs.len() - i > 1 && cs[i] == '{' && cs[i + 1] == '[' {
            match find_close_exec(cs, i + 2) {
                None => {
                    return Err(i);
                }
                Some(j) => {
                    proof { lemma_find_close(cs@, i as int + 2); }
                    // split_trim of cs[i+2 .. j]
                    let s0 = i + 2;
                    let l = j > s0 && cs[s0] == '-';
                    let a = if l { s0 + 1 } else { s0 };
                    let r = j > a && cs[j - 1] == '-';
                    let b = if r { j - 1 } else { j };
                    let inner = vec_of(cs, a, b);
                    proof {
                        let body = cs@.subrange(s0 as int, j as int);
                        assert(split_trim(body).0 == l);
                        assert(split_trim(body).1 == r);
                        assert(split_trim(body).2 =~= cs@.subrange(a as int, b as int));
                    }
                    let ghost before = view_toks(out@);
                    let ghost acc_before = acc@;
                    if acc.is_empty() {
                    } else {
                        out.push(Tok::Text(acc, acc_start));
                    }
                    out.push(Tok::Tag(l, r, inner, i));
                    acc = Vec::new();
                    proof {
                        let body = cs@.subrange(s0 as int, j as int);
                        assert(view_toks(out@) =~= flush(acc_before, before).push(STok::Tag(l, r, split_trim(body).2)));
                    }
                    i = j + 2;
                }
            }
        } else if cs[i] != '{' {
            // A run of characters that are not `{`.
            if acc.len() == 0 {
                acc_start = i;
            }
            let mut j = i + 1;
            while j < cs.len() && cs[j] != '{'
                invariant
                    i < j <= cs@.len(),
                    forall|m: int| i <= m < j ==> cs@[m] != '{',
                decreases cs@.len() - j,
            {
                j += 1;
            }
            proof { lemma_lex_run(cs@, i as int, j as int, acc@, view_toks(out@)); }
            let ghost acc_before = acc@;
            acc.extend_from_slice(vstd::slice::slice_subrange(cs.as_slice(), i, j));
            proof { assert(acc@ =~= acc_before + cs@.subrange(i as int, j as int)); }
            i = j;
        } else {
            let c = cs[i];
            if acc.len() == 0 {
                acc_start = i;
            }
            acc.push(c);
            i += 1;
        }
    }
    proof { reveal_with_fuel(lex_from, 2); }
    let ghost before = view_toks(out@);
    let ghost acc_before = acc@;
    if !acc.is_empty() {
        out.push(Tok::Text(acc, acc_start));
    }
    proof { assert(view_toks(out@) =~= flush(acc_before, before)); }
    Ok(out)
}

} // verus!
