//! Any text can be output as a literal (`literal_output`, `Literal.lean`).
//!
//! Writing `{[` as the delimiter escape `{[{]}` and nothing else, a template
//! that is that text renders to exactly that text, whatever the data (if it is
//! fit) and the partials are. This goes through the lexer, the trimming, the
//! parser and the evaluation.

#[cfg(verus_only)]
use crate::partials::pparse_seq;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::data::*;
#[cfg(verus_only)]
use crate::eval::*;
#[cfg(verus_only)]
use crate::html::*;
#[cfg(verus_only)]
use crate::lex::*;
#[cfg(verus_only)]
use crate::proofs::lexrel::*;
#[cfg(verus_only)]
use crate::parse::parse_source;
#[cfg(verus_only)]
use crate::proofs::props::render_spec;
#[cfg(verus_only)]
use crate::trim::*;
#[cfg(verus_only)]
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// `literalSource`: the text, with `{[` written as `{[{]}`.
pub open spec fn literal_source(s: Seq<char>) -> Seq<char> {
    enc_text(s)
}

/// The nodes of a template that is only that text: none for no text.
pub open spec fn literal_nodes(s: Seq<char>) -> SNodes {
    if s.len() == 0 {
        SNodes::Nil
    } else {
        SNodes::Cons(Box::new(SNode::Text(s)), Box::new(SNodes::Nil))
    }
}

/// What the text starts with, written, is not a `[` if the text does not start with one.
pub proof fn lemma_enc_first(rest: Seq<char>)
    requires rest.len() > 0, rest[0] != '[',
    ensures enc_text(rest).len() > 0, enc_text(rest)[0] != '[',
{
    reveal_with_fuel(enc_text, 2);
}

/// The lexer, on text written back, gives that text: after `acc`, which is
/// already read, the rest is `rest`, and the source from `i` is `rest` written.
pub proof fn lemma_lex_literal(cs: Seq<char>, i: int, acc: Seq<char>, out: Seq<STok>, rest: Seq<char>)
    requires
        0 <= i <= cs.len(),
        cs.skip(i) == enc_text(rest),
        acc.len() > 0 && acc[acc.len() - 1] == '{' ==> rest.len() == 0 || rest[0] != '[',
    ensures lex_from(cs, i, acc, out) == Ok::<Seq<STok>, Error>(flush(acc + rest, out)),
    decreases rest.len(),
{
    reveal_with_fuel(lex_from, 2);
    reveal_with_fuel(enc_text, 2);
    if rest.len() == 0 {
        assert(cs.skip(i).len() == 0);
        assert(i >= cs.len());
        assert(acc + rest =~= acc);
    } else if rest.len() >= 2 && rest[0] == '{' && rest[1] == '[' {
        // `{[` is written `{[{]}`: the lexer sees the escape.
        let rest2 = rest.skip(2);
        assert(cs.skip(i) == seq!['{', '[', '{', ']', '}'] + enc_text(rest2));
        let pre = seq!['{', '[', '{', ']', '}'];
        assert(cs.skip(i).len() >= 5);
        assert forall|k: int| 0 <= k < 5 implies cs[i + k] == pre[k] by {
            assert(cs.skip(i)[k] == cs[i + k]);
            assert((pre + enc_text(rest2))[k] == pre[k]);
        }
        assert(cs[i] == '{' && cs[i + 1] == '[' && cs[i + 2] == '{' && cs[i + 3] == ']' && cs[i + 4] == '}');
        assert(is_escape(cs, i));
        assert(cs.skip(i).skip(5) =~= cs.skip(i + 5));
        assert((pre + enc_text(rest2)).skip(5) =~= enc_text(rest2));
        assert(cs.skip(i + 5) =~= enc_text(rest2));
        lemma_lex_literal(cs, i + 5, acc.push('{').push('['), out, rest2);
        assert(acc.push('{').push('[') + rest2 =~= acc + rest);
    } else {
        let c = rest[0];
        let rest1 = rest.skip(1);
        assert(cs.skip(i) == seq![c] + enc_text(rest1));
        assert(cs.skip(i)[0] == cs[i]);
        assert((seq![c] + enc_text(rest1))[0] == c);
        assert(cs[i] == c);
        assert(cs.skip(i).skip(1) =~= cs.skip(i + 1));
        assert((seq![c] + enc_text(rest1)).skip(1) =~= enc_text(rest1));
        assert(cs.skip(i + 1) =~= enc_text(rest1));
        // The next character is not a `[` (or this would be `{[`, written as an escape).
        if c == '{' {
            if rest.len() >= 2 {
                assert(rest[1] != '[');
                lemma_enc_first(rest1);
                assert(cs.skip(i + 1)[0] == cs[i + 1]);
                assert(cs[i + 1] != '[');
            } else {
                assert(rest1.len() == 0);
                assert(enc_text(rest1).len() == 0);
            }
        }
        assert(!is_escape(cs, i));
        assert(!is_open(cs, i));
        lemma_lex_literal(cs, i + 1, acc.push(c), out, rest1);
        assert(acc.push(c) + rest1 =~= acc + rest);
    }
}

/// Reading a template that is a text written back gives that text.
pub proof fn literal_loads(s: Seq<char>)
    ensures parse_source(literal_source(s)) == Ok::<SNodes, Error>(literal_nodes(s)),
{
    let cs = enc_text(s);
    assert(cs.skip(0) =~= cs);
    assert(Seq::<char>::empty() + s =~= s);
    lemma_lex_literal(cs, 0, Seq::empty(), Seq::empty(), s);
    reveal_with_fuel(trim_from, 3);
    reveal_with_fuel(parse_from, 3);
    reveal_with_fuel(to_snodes, 3);
    if s.len() == 0 {
        assert(flush(s, Seq::<STok>::empty()) =~= Seq::<STok>::empty());
        assert(apply_trim(Seq::<STok>::empty()) =~= Seq::<SItem>::empty());
    } else {
        let toks = seq![STok::Text(s)];
        assert(flush(s, Seq::<STok>::empty()) =~= toks);
        let st0 = TrimSt { out: Seq::empty(), strip: false };
        assert(trim_step(st0, STok::Text(s)).out =~= seq![SItem::Text(s)]);
        assert(trim_from(toks, 1, trim_step(st0, STok::Text(s))) == trim_step(st0, STok::Text(s)).out);
        assert(apply_trim(toks) =~= seq![SItem::Text(s)]);
        let items = seq![SItem::Text(s)];
        let p0 = PSt { top: Seq::empty(), stack: Seq::empty() };
        let p1 = st_add(p0, SNode::Text(s));
        assert(p1.top =~= seq![SNode::Text(s)] && p1.stack.len() == 0);
        assert(parse_from(items, 1, p1) == Some(p1));
        assert(to_snodes(p1.top) == literal_nodes(s)) by {
            assert(p1.top.skip(1) =~= Seq::<SNode>::empty());
        }
    }
}

/// What a template that is only that text is evaluated to: that text.
pub proof fn literal_eval(env: Env, st: SHtml, s: Seq<char>)
    ensures eval_nodes(env, st, literal_nodes(s)) == Ok::<Seq<char>, Error>(s),
{
    reveal_with_fuel(eval_nodes, 3);
    reveal_with_fuel(eval_node, 2);
    
    if s.len() > 0 {
        assert(eval_node(env, st, SNode::Text(s)) == Ok::<Seq<char>, Error>(s));
        assert(s + Seq::<char>::empty() =~= s);
    } else {
        assert(s =~= Seq::<char>::empty());
    }
}

/// `literal_output`: any text can be output as a literal: the template that
/// is the text, `{[` written as `{[{]}`, renders to exactly the text, whatever
/// the data (if it is fit) and the partials are, where the analysis accepts
/// it.
pub proof fn literal_output(s: Seq<char>, data: Value, ps: Seq<(Seq<char>, Seq<char>)>, p: SPolicy)
    requires root_ok(data), analyze_nodes(p, SHtml::Data, literal_nodes(s)) is Some,
    ensures render_spec(literal_source(s), data, ps, p) == Ok::<Seq<char>, Error>(s),
{
    literal_loads(s);
    literal_eval(start_env(root_of(data), pparse_seq(ps), p), SHtml::Data, s);
}

} // verus!
