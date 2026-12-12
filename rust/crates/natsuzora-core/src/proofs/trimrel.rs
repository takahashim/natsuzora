//! What whitespace control leaves alone: the tags
//! (`applyTrim_tags` in `formal/Natsuzora/TrimProofs.lean`).
//!
//! The trimming changes texts, and only texts: the tags, comments apart,
//! come out as they went in, in the same order.

#[cfg(verus_only)]
use crate::lex::*;
#[cfg(verus_only)]
use crate::trim::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// `tagsOf`: the insides of the tag items, in order.
pub open spec fn tags_of(items: Seq<SItem>) -> Seq<Seq<char>>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else {
        tags_of(items.drop_last()) + (match items[items.len() - 1] {
            SItem::Tag(inner) => seq![inner],
            SItem::Text(_) => Seq::empty(),
        })
    }
}

/// What a token adds to `tokTags`: the inside of a tag that is not a comment.
pub open spec fn tok_tags_of(t: STok) -> Seq<Seq<char>> {
    match t {
        STok::Tag(_, _, inner) => if inner.len() > 0 && inner[0] == '%' { Seq::empty() } else { seq![inner] },
        STok::Text(_) => Seq::empty(),
    }
}

/// `tokTags`: the insides of the tags among the tokens, comments left out.
pub open spec fn tok_tags(ts: Seq<STok>) -> Seq<Seq<char>>
    decreases ts.len(),
{
    if ts.len() == 0 { Seq::empty() } else { tok_tags_of(ts[0]) + tok_tags(ts.skip(1)) }
}

pub proof fn lemma_tags_of_push(items: Seq<SItem>, x: SItem)
    ensures tags_of(items.push(x)) == tags_of(items) + (match x {
        SItem::Tag(inner) => seq![inner],
        SItem::Text(_) => Seq::empty(),
    }),
{
    assert(items.push(x).drop_last() =~= items);
    reveal_with_fuel(tags_of, 2);
}

/// Replacing a text item by another text item leaves the tags as they are.
pub proof fn lemma_tags_update_text(items: Seq<SItem>, k: int, x: Seq<char>)
    requires 0 <= k < items.len(), items[k] is Text,
    ensures tags_of(items.update(k, SItem::Text(x))) == tags_of(items),
    decreases items.len(),
{
    reveal_with_fuel(tags_of, 2);
    let u = items.update(k, SItem::Text(x));
    if k == items.len() - 1 {
        assert(u.drop_last() =~= items.drop_last());
    } else {
        assert(u.drop_last() =~= items.drop_last().update(k, SItem::Text(x)));
        lemma_tags_update_text(items.drop_last(), k, x);
        assert(u[u.len() - 1] == items[items.len() - 1]);
    }
}

/// The left trim of the last text leaves the tags as they are.
pub proof fn lemma_trim_last_tags(out: Seq<SItem>, n: int)
    ensures tags_of(trim_last_at(out, n)) == tags_of(out),
    decreases n,
{
    reveal_with_fuel(trim_last_at, 2);
    if 0 < n <= out.len() {
        match out[n - 1] {
            SItem::Text(s) => {
                lemma_tags_update_text(out, n - 1, trim_trailing(s));
            }
            SItem::Tag(_) => {
                lemma_trim_last_tags(out, n - 1);
            }
        }
    }
}

/// One step of the trimming adds what the token adds to `tokTags`.
pub proof fn lemma_trim_step_tags(st: TrimSt, t: STok)
    ensures tags_of(trim_step(st, t).out) == tags_of(st.out) + tok_tags_of(t),
{
    match t {
        STok::Text(s) => {
            let s2 = if st.strip { trim_leading(s) } else { s };
            if s2.len() != 0 {
                lemma_tags_of_push(st.out, SItem::Text(s2));
            }
            assert(tags_of(st.out) + Seq::<Seq<char>>::empty() =~= tags_of(st.out));
        }
        STok::Tag(l, r, inner) => {
            let out = if l { trim_last_text(st.out) } else { st.out };
            if l {
                lemma_trim_last_tags(st.out, st.out.len() as int);
            }
            let is_comment = inner.len() > 0 && inner[0] == '%';
            if !is_comment {
                lemma_tags_of_push(out, SItem::Tag(inner));
            }
            assert(tags_of(out) + Seq::<Seq<char>>::empty() =~= tags_of(out));
        }
    }
}

/// From token `i` on, the trimming keeps the tags of the tokens it still reads.
pub proof fn lemma_trim_from_tags(toks: Seq<STok>, i: int, st: TrimSt)
    requires 0 <= i <= toks.len(),
    ensures tags_of(trim_from(toks, i, st)) == tags_of(st.out) + tok_tags(toks.skip(i)),
    decreases toks.len() - i,
{
    reveal_with_fuel(trim_from, 2);
    reveal_with_fuel(tok_tags, 2);
    if i >= toks.len() {
        assert(toks.skip(i) =~= Seq::<STok>::empty());
        assert(tags_of(st.out) + Seq::<Seq<char>>::empty() =~= tags_of(st.out));
    } else {
        let st2 = trim_step(st, toks[i]);
        lemma_trim_step_tags(st, toks[i]);
        lemma_trim_from_tags(toks, i + 1, st2);
        assert(toks.skip(i).skip(1) =~= toks.skip(i + 1));
        assert(toks.skip(i)[0] == toks[i]);
        assert(tags_of(st.out) + (tok_tags_of(toks[i]) + tok_tags(toks.skip(i + 1)))
            =~= (tags_of(st.out) + tok_tags_of(toks[i])) + tok_tags(toks.skip(i + 1)));
    }
}

/// `applyTrim_tags`: the trimming keeps the tags (comments apart), in order.
pub proof fn apply_trim_tags(toks: Seq<STok>)
    ensures tags_of(apply_trim(toks)) == tok_tags(toks),
{
    let st0 = TrimSt { out: Seq::empty(), strip: false };
    lemma_trim_from_tags(toks, 0, st0);
    reveal_with_fuel(tags_of, 2);
    assert(toks.skip(0) =~= toks);
    assert(tags_of(Seq::<SItem>::empty()) =~= Seq::<Seq<char>>::empty());
    assert(Seq::<Seq<char>>::empty() + tok_tags(toks) =~= tok_tags(toks));
}

} // verus!
