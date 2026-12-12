//! Whitespace control (spec.md section 4.3) and the removal of comments.
//!
//! The specification is a port of `applyTrim` and its helpers in
//! `formal/Natsuzora/Lexer.lean`. A right trim (`-]}`) removes the
//! leading blanks and one line break from the next text; a left trim
//! (`{[-`) removes the blanks after the last line break of the
//! previous text, if only blanks follow it.

use crate::lex::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// An item: text, or the inner text of a tag that is not a comment.
/// The `usize` is where the token it comes from starts in the source (see
/// `Tok`); it does not take part in the specification.
pub enum Item {
    Text(Vec<char>, usize),
    Tag(Vec<char>, usize),
}

pub ghost enum SItem {
    Text(Seq<char>),
    Tag(Seq<char>),
}

pub open spec fn view_item(t: Item) -> SItem {
    match t {
        Item::Text(s, _) => SItem::Text(s@),
        Item::Tag(s, _) => SItem::Tag(s@),
    }
}

pub open spec fn view_items(ts: Seq<Item>) -> Seq<SItem> {
    Seq::new(ts.len(), |i: int| view_item(ts[i]))
}

pub open spec fn is_hspace(c: char) -> bool {
    c == ' ' || c == '\t'
}

pub open spec fn is_break(c: char) -> bool {
    c == '\n' || c == '\r'
}

/// The index of the first character that is not a space or a tab.
pub open spec fn skip_hspace(s: Seq<char>, i: int) -> int
    decreases s.len() - i,
{
    if i < 0 || i >= s.len() || !is_hspace(s[i]) { i } else { skip_hspace(s, i + 1) }
}

/// `trimLeadingL`: where the text starts after a right trim.
pub open spec fn trim_leading_start(s: Seq<char>) -> int {
    let k = skip_hspace(s, 0);
    if k >= s.len() {
        s.len() as int
    } else if s[k] == '\n' {
        k + 1
    } else if s[k] == '\r' {
        if k + 1 < s.len() && s[k + 1] == '\n' { k + 2 } else { k + 1 }
    } else {
        0
    }
}

/// The index just after the last line break at or before `n`, or 0.
pub open spec fn break_end(s: Seq<char>, n: int) -> int
    decreases n,
{
    if n <= 0 || n > s.len() { 0 } else if is_break(s[n - 1]) { n } else { break_end(s, n - 1) }
}

/// `trimTrailingL`: where the text ends after a left trim.
pub open spec fn trim_trailing_end(s: Seq<char>) -> int {
    let e = break_end(s, s.len() as int);
    if forall|j: int| e <= j < s.len() ==> #[trigger] is_hspace(s[j]) { e } else { s.len() as int }
}

pub proof fn lemma_break_end_le(s: Seq<char>, n: int)
    ensures 0 <= break_end(s, n) <= if n > s.len() || n < 0 { 0 } else { n },
    decreases n,
{
    if n > 0 && n <= s.len() && !is_break(s[n - 1]) {
        lemma_break_end_le(s, n - 1);
    }
}

pub proof fn lemma_trim_trailing_end_le(s: Seq<char>)
    ensures 0 <= trim_trailing_end(s) <= s.len(),
{
    lemma_break_end_le(s, s.len() as int);
}

pub open spec fn trim_leading(s: Seq<char>) -> Seq<char> {
    s.skip(trim_leading_start(s))
}

pub open spec fn trim_trailing(s: Seq<char>) -> Seq<char> {
    s.subrange(0, trim_trailing_end(s))
}

/// `modifyLastText trimTrailing`: among the first `n` items, the last
/// text item (past any tags) is left-trimmed.
pub open spec fn trim_last_at(out: Seq<SItem>, n: int) -> Seq<SItem>
    decreases n,
{
    if n <= 0 || n > out.len() {
        out
    } else {
        match out[n - 1] {
            SItem::Text(s) => out.update(n - 1, SItem::Text(trim_trailing(s))),
            SItem::Tag(_) => trim_last_at(out, n - 1),
        }
    }
}

pub open spec fn trim_last_text(out: Seq<SItem>) -> Seq<SItem> {
    trim_last_at(out, out.len() as int)
}

pub ghost struct TrimSt {
    pub out: Seq<SItem>,
    pub strip: bool,
}

/// `TrimState.step`.
pub open spec fn trim_step(st: TrimSt, t: STok) -> TrimSt {
    match t {
        STok::Text(s) => {
            let s2 = if st.strip { trim_leading(s) } else { s };
            TrimSt {
                out: if s2.len() == 0 { st.out } else { st.out.push(SItem::Text(s2)) },
                strip: false,
            }
        },
        STok::Tag(l, r, inner) => {
            let out = if l { trim_last_text(st.out) } else { st.out };
            let is_comment = inner.len() > 0 && inner[0] == '%';
            TrimSt {
                out: if is_comment { out } else { out.push(SItem::Tag(inner)) },
                strip: r || st.strip,
            }
        },
    }
}

pub open spec fn trim_from(toks: Seq<STok>, i: int, st: TrimSt) -> Seq<SItem>
    decreases toks.len() - i,
{
    if i < 0 || i >= toks.len() {
        st.out
    } else {
        trim_from(toks, i + 1, trim_step(st, toks[i]))
    }
}

/// `applyTrim`.
pub open spec fn apply_trim(toks: Seq<STok>) -> Seq<SItem> {
    trim_from(toks, 0, TrimSt { out: Seq::empty(), strip: false })
}

fn is_hspace_exec(c: char) -> (r: bool)
    ensures r == is_hspace(c),
{
    c == ' ' || c == '\t'
}

fn is_break_exec(c: char) -> (r: bool)
    ensures r == is_break(c),
{
    c == '\n' || c == '\r'
}

/// `trim_leading_start`.
pub fn trim_leading_start_exec(cs: &Vec<char>) -> (st: usize)
    ensures st == trim_leading_start(cs@),
{
    let mut k = 0;
    while k < cs.len() && is_hspace_exec(cs[k])
        invariant
            k <= cs@.len(),
            skip_hspace(cs@, 0) == skip_hspace(cs@, k as int),
        decreases cs@.len() - k,
    {
        k += 1;
    }
    if k >= cs.len() {
        cs.len()
    } else if cs[k] == '\n' {
        k + 1
    } else if cs[k] == '\r' {
        if cs.len() - k > 1 && cs[k + 1] == '\n' { k + 2 } else { k + 1 }
    } else {
        0
    }
}

/// `trim_trailing_end`.
pub fn trim_trailing_end_exec(cs: &Vec<char>) -> (e: usize)
    ensures e == trim_trailing_end(cs@),
{
    let mut k = cs.len();
    while k > 0 && !is_break_exec(cs[k - 1])
        invariant
            k <= cs@.len(),
            break_end(cs@, cs@.len() as int) == break_end(cs@, k as int),
        decreases k,
    {
        k -= 1;
    }
    proof {
        reveal_with_fuel(break_end, 2);
        assert(break_end(cs@, k as int) == k);
    }
    let mut j = k;
    while j < cs.len()
        invariant
            k <= j <= cs@.len(),
            break_end(cs@, cs@.len() as int) == k,
            forall|m: int| k <= m < j ==> #[trigger] is_hspace(cs@[m]),
        decreases cs@.len() - j,
    {
        if !is_hspace_exec(cs[j]) {
            proof {
                reveal_with_fuel(break_end, 2);
                assert(!is_hspace(cs@[j as int]));
                assert(!(forall|m: int| break_end(cs@, cs@.len() as int) <= m < cs@.len() ==> #[trigger] is_hspace(cs@[m])));
            }
            return cs.len();
        }
        j += 1;
    }
    proof { reveal_with_fuel(break_end, 2); }
    k
}

/// The characters from index `a`.
pub fn skip_vec(cs: &Vec<char>, a: usize) -> (r: Vec<char>)
    requires a <= cs@.len(),
    ensures r@ == cs@.skip(a as int),
{
    vec_of(cs, a, cs.len())
}

/// The first `b` characters.
pub fn take_vec(cs: &Vec<char>, b: usize) -> (r: Vec<char>)
    requires b <= cs@.len(),
    ensures r@ == cs@.subrange(0, b as int),
{
    vec_of(cs, 0, b)
}

/// `trim_last_text`, in place.
pub fn trim_last_text_exec(out: &mut Vec<Item>)
    ensures view_items(final(out)@) == trim_last_text(view_items(old(out)@)),
{
    let ghost orig = view_items(old(out)@);
    let mut n = out.len();
    while n > 0
        invariant
            n <= out@.len(),
            out@ == old(out)@,
            orig == view_items(old(out)@),
            trim_last_text(orig) == trim_last_at(view_items(out@), n as int),
        decreases n,
    {
        match &out[n - 1] {
            Item::Text(s, pos) => {
                let e = trim_trailing_end_exec(s);
                proof { lemma_trim_trailing_end_le(s@); }
                let t = take_vec(s, e);
                let ghost before = view_items(out@);
                proof {
                    reveal_with_fuel(trim_last_at, 2);
                    assert(before[n as int - 1] == SItem::Text(s@));
                    assert(trim_last_at(before, n as int) == before.update(n as int - 1, SItem::Text(trim_trailing(s@))));
                }
                out.set(n - 1, Item::Text(t, *pos));
                proof {
                    assert(view_items(out@) =~= before.update(n as int - 1, SItem::Text(trim_trailing(s@))));
                    assert(trim_last_text(orig) == view_items(out@));
                    assert(view_items(out@) == trim_last_text(view_items(old(out)@)));
                }
                return;
            }
            Item::Tag(_, _) => {
                proof { reveal_with_fuel(trim_last_at, 2); }
                n -= 1;
            }
        }
    }
}

/// `apply_trim`.
pub fn trim_exec(toks: &Vec<Tok>) -> (r: Vec<Item>)
    ensures view_items(r@) == apply_trim(view_toks(toks@)),
{
    let mut out: Vec<Item> = Vec::new();
    let mut strip = false;
    proof { assert(view_items(out@) =~= Seq::<SItem>::empty()); }
    let mut i = 0;
    while i < toks.len()
        invariant
            i <= toks@.len(),
            trim_from(view_toks(toks@), i as int, TrimSt { out: view_items(out@), strip })
                == apply_trim(view_toks(toks@)),
        decreases toks@.len() - i,
    {
        proof { reveal_with_fuel(trim_from, 2); }
        let ghost st = TrimSt { out: view_items(out@), strip };
        match &toks[i] {
            Tok::Text(s, pos) => {
                let s2 = if strip {
                    let k = trim_leading_start_exec(s);
                    skip_vec(s, k)
                } else {
                    vec_of(s, 0, s.len())
                };
                proof { assert(s2@ == (if st.strip { trim_leading(s@) } else { s@ })); }
                if s2.len() != 0 {
                    let ghost before = view_items(out@);
                    out.push(Item::Text(s2, *pos));
                    proof { assert(view_items(out@) =~= before.push(SItem::Text(s2@))); }
                }
                strip = false;
            }
            Tok::Tag(l, r, inner, pos) => {
                if *l {
                    trim_last_text_exec(&mut out);
                }
                let is_comment = inner.len() > 0 && inner[0] == '%';
                if !is_comment {
                    let ghost before = view_items(out@);
                    let copy = vec_of(inner, 0, inner.len());
                    out.push(Item::Tag(copy, *pos));
                    proof {
                        assert(copy@ =~= inner@);
                        assert(view_items(out@) =~= before.push(SItem::Tag(inner@)));
                    }
                }
                strip = *r || strip;
            }
        }
        proof {
            assert(view_toks(toks@)[i as int] == view_tok(toks@[i as int]));
        }
        i += 1;
    }
    proof { reveal_with_fuel(trim_from, 2); }
    out
}

} // verus!
