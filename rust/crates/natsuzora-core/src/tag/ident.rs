//! Characters, identifiers and reserved words inside a tag (bnf.md
//! `ident`, spec.md 4.4), and whitespace scanning.

use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

pub open spec fn is_ws(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

pub open spec fn is_alpha(c: char) -> bool {
    ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')
}

pub open spec fn is_digit(c: char) -> bool {
    '0' <= c && c <= '9'
}

pub open spec fn is_id_char(c: char) -> bool {
    is_alpha(c) || is_digit(c) || c == '_'
}

/// The reserved words (spec.md 2.2).
pub open spec fn is_reserved(w: Seq<char>) -> bool {
    w =~= seq!['i', 'f'] || w =~= seq!['u', 'n', 'l', 'e', 's', 's'] || w =~= seq!['e', 'l', 's', 'e']
        || w =~= seq!['e', 'a', 'c', 'h'] || w =~= seq!['a', 's'] || w =~= seq!['i', 'n']
        || w =~= seq!['o', 'f'] || w =~= seq!['u', 'n', 's', 'e', 'c', 'u', 'r', 'e']
        || w =~= seq!['t', 'r', 'u', 'e'] || w =~= seq!['f', 'a', 'l', 's', 'e']
        || w =~= seq!['n', 'u', 'l', 'l']
        || w =~= seq!['i', 'n', 'c', 'l', 'u', 'd', 'e']
}

/// The first index at or after `i` where `p` fails.
pub open spec fn skip_while(cs: Seq<char>, i: int, p: spec_fn(char) -> bool) -> int
    decreases cs.len() - i,
{
    if i < 0 || i >= cs.len() || !p(cs[i]) { i } else { skip_while(cs, i + 1, p) }
}

/// `WS?`
pub open spec fn ws_opt(cs: Seq<char>, i: int) -> int {
    skip_while(cs, i, |c: char| is_ws(c))
}

/// `WS+`: the position after the whitespace, or none.
pub open spec fn ws_plus(cs: Seq<char>, i: int) -> Option<int> {
    if 0 <= i < cs.len() && is_ws(cs[i]) { Some(ws_opt(cs, i + 1)) } else { None }
}

/// The end of the identifier characters starting at `i`.
pub open spec fn word_end(cs: Seq<char>, i: int) -> int {
    skip_while(cs, i, |c: char| is_id_char(c))
}

/// `IDENT`: a letter first, and not a reserved word.
pub open spec fn is_ident(w: Seq<char>) -> bool {
    w.len() > 0 && is_alpha(w[0]) && !is_reserved(w)
}

/// `NAME_SEGMENT`: a letter first (a reserved word is fine).
pub open spec fn is_name_seg(w: Seq<char>) -> bool {
    w.len() > 0 && is_alpha(w[0])
}

pub fn is_ws_exec(c: char) -> (r: bool)
    ensures r == is_ws(c),
{
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

pub fn is_alpha_exec(c: char) -> (r: bool)
    ensures r == is_alpha(c),
{
    ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')
}

pub fn is_id_char_exec(c: char) -> (r: bool)
    ensures r == is_id_char(c),
{
    is_alpha_exec(c) || ('0' <= c && c <= '9') || c == '_'
}

/// `ws_opt`.
pub fn ws_opt_exec(cs: &Vec<char>, i: usize) -> (r: usize)
    requires i <= cs@.len(),
    ensures r == ws_opt(cs@, i as int), i <= r <= cs@.len(),
{
    let mut k = i;
    while k < cs.len() && is_ws_exec(cs[k])
        invariant
            i <= k <= cs@.len(),
            ws_opt(cs@, i as int) == ws_opt(cs@, k as int),
        decreases cs@.len() - k,
    {
        k += 1;
    }
    k
}

/// `word_end`.
pub fn word_end_exec(cs: &Vec<char>, i: usize) -> (r: usize)
    requires i <= cs@.len(),
    ensures r == word_end(cs@, i as int), i <= r <= cs@.len(),
{
    let mut k = i;
    while k < cs.len() && is_id_char_exec(cs[k])
        invariant
            i <= k <= cs@.len(),
            word_end(cs@, i as int) == word_end(cs@, k as int),
        decreases cs@.len() - k,
    {
        k += 1;
    }
    k
}

/// `ws_plus`.
pub fn ws_plus_exec(cs: &Vec<char>, i: usize) -> (r: Option<usize>)
    requires i <= cs@.len(),
    ensures
        match r {
            Some(a) => ws_plus(cs@, i as int) == Some(a as int) && a <= cs@.len(),
            None => ws_plus(cs@, i as int) is None,
        },
{
    if i < cs.len() && is_ws_exec(cs[i]) {
        Some(ws_opt_exec(cs, i + 1))
    } else {
        None
    }
}

/// `cs[a..b]` equals the literal `lit`.
pub fn eq_lit(cs: &Vec<char>, a: usize, b: usize, lit: &[char]) -> (r: bool)
    requires a <= b <= cs@.len(),
    ensures r == (cs@.subrange(a as int, b as int) =~= lit@),
{
    if b - a != lit.len() {
        return false;
    }
    let mut k = 0;
    while k < lit.len()
        invariant
            0 <= k <= lit@.len(),
            b - a == lit@.len(),
            a + lit@.len() <= cs@.len(),
            forall|m: int| 0 <= m < k ==> cs@[a as int + m] == lit@[m],
        decreases lit@.len() - k,
    {
        if cs[a + k] != lit[k] {
            proof { assert(!(cs@.subrange(a as int, b as int) =~= lit@)); }
            return false;
        }
        k += 1;
    }
    proof { assert(cs@.subrange(a as int, b as int) =~= lit@); }
    true
}

/// Views of nested character vectors.
pub open spec fn vview(vs: Seq<Vec<char>>) -> Seq<Seq<char>> {
    Seq::new(vs.len(), |k: int| vs[k]@)
}

pub fn is_reserved_exec(w: &Vec<char>) -> (r: bool)
    ensures r == is_reserved(w@),
{
    let n = w.len();
    let r = eq_lit(w, 0, n, &['i', 'f'])
        || eq_lit(w, 0, n, &['u', 'n', 'l', 'e', 's', 's'])
        || eq_lit(w, 0, n, &['e', 'l', 's', 'e'])
        || eq_lit(w, 0, n, &['e', 'a', 'c', 'h'])
        || eq_lit(w, 0, n, &['a', 's'])
        || eq_lit(w, 0, n, &['i', 'n'])
        || eq_lit(w, 0, n, &['o', 'f'])
        || eq_lit(w, 0, n, &['u', 'n', 's', 'e', 'c', 'u', 'r', 'e'])
        || eq_lit(w, 0, n, &['t', 'r', 'u', 'e'])
        || eq_lit(w, 0, n, &['f', 'a', 'l', 's', 'e'])
        || eq_lit(w, 0, n, &['n', 'u', 'l', 'l'])
        || eq_lit(w, 0, n, &['i', 'n', 'c', 'l', 'u', 'd', 'e']);
    proof { assert(w@.subrange(0, n as int) =~= w@); }
    r
}

pub fn is_ident_exec(w: &Vec<char>) -> (r: bool)
    ensures r == is_ident(w@),
{
    w.len() > 0 && is_alpha_exec(w[0]) && !is_reserved_exec(w)
}

pub fn is_name_seg_exec(w: &Vec<char>) -> (r: bool)
    ensures r == is_name_seg(w@),
{
    w.len() > 0 && is_alpha_exec(w[0])
}

} // verus!
