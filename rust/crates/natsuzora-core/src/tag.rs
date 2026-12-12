//! Reading the inside of a tag (bnf.md, spec.md 2.2, 4.4 to 4.5).
//!
//! The specification is a port of `parseTag` and its helpers in
//! `formal/Natsuzora/Parser.lean`, over a character sequence and a
//! position instead of a list.

use crate::lex::vec_of;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

// ---------------------------------------------------------------- spec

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

/// Split at every `c`, keeping empty parts.
pub open spec fn split_acc(
    s: Seq<char>,
    c: char,
    i: int,
    cur: Seq<char>,
    done: Seq<Seq<char>>,
) -> Seq<Seq<char>>
    decreases s.len() - i,
{
    if i < 0 || i >= s.len() {
        done.push(cur)
    } else if s[i] == c {
        split_acc(s, c, i + 1, Seq::empty(), done.push(cur))
    } else {
        split_acc(s, c, i + 1, cur.push(s[i]), done)
    }
}

pub open spec fn split_on(s: Seq<char>, c: char) -> Seq<Seq<char>> {
    split_acc(s, c, 0, Seq::empty(), Seq::empty())
}

/// `PATH ::= IDENT ("." IDENT)*`: the segments and the position after it.
pub open spec fn parse_path(cs: Seq<char>, i: int) -> Option<(Seq<Seq<char>>, int)> {
    let e = skip_while(cs, i, |c: char| is_id_char(c) || c == '.');
    if e <= i || i < 0 {
        None
    } else {
        let segs = split_on(cs.subrange(i, e), '.');
        if forall|k: int| 0 <= k < segs.len() ==> #[trigger] is_ident(segs[k]) {
            Some((segs, e))
        } else {
            None
        }
    }
}

/// `NAME ::= "/" NAME_SEGMENT ("/" NAME_SEGMENT)*`: the name (with its
/// slashes) and the position after it.
pub open spec fn parse_include_name(cs: Seq<char>, i: int) -> Option<(Seq<char>, int)> {
    let e = skip_while(cs, i, |c: char| is_id_char(c) || c == '/');
    if e <= i || i < 0 {
        None
    } else {
        let parts = split_on(cs.subrange(i, e), '/');
        if parts.len() >= 2 && parts[0].len() == 0
            && (forall|k: int| 1 <= k < parts.len() ==> #[trigger] is_name_seg(parts[k]))
        {
            Some((cs.subrange(i, e), e))
        } else {
            None
        }
    }
}

/// `INCLUDE_ARG ::= IDENT WS? "=" WS? PATH`.
pub open spec fn parse_include_arg(cs: Seq<char>, i: int)
    -> Option<((Seq<char>, Seq<Seq<char>>), int)>
{
    let e1 = word_end(cs, i);
    if e1 <= i || !is_ident(cs.subrange(i, e1)) {
        None
    } else {
        let j = ws_opt(cs, e1);
        if j < cs.len() && cs[j] == '=' {
            match parse_path(cs, ws_opt(cs, j + 1)) {
                Some((p, e)) => Some(((cs.subrange(i, e1), p), e)),
                None => None,
            }
        } else {
            None
        }
    }
}

/// `(WS+ INCLUDE_ARG)*`, as many as can be read; trailing whitespace is left.
pub open spec fn parse_include_args(cs: Seq<char>, i: int, fuel: nat)
    -> Option<(Seq<(Seq<char>, Seq<Seq<char>>)>, int)>
    decreases fuel,
{
    if fuel == 0 || i >= cs.len() || !is_ws(cs[i]) {
        Some((Seq::empty(), i))
    } else {
        let r = ws_opt(cs, i);
        if r >= cs.len() {
            Some((Seq::empty(), i))
        } else {
            match parse_include_arg(cs, r) {
                None => None,
                Some((kv, i2)) => match parse_include_args(cs, i2, (fuel - 1) as nat) {
                    None => None,
                    Some((rest, i3)) => Some((seq![kv] + rest, i3)),
                },
            }
        }
    }
}

pub open spec fn keys_distinct(args: Seq<(Seq<char>, Seq<Seq<char>>)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < args.len() ==> (#[trigger] args[a]).0 != (#[trigger] args[b]).0
}

/// The tags (`Spec/Types.lean`, `Tag`), with `Seq<char>` payloads.
pub ghost enum STag {
    Var(Seq<Seq<char>>, Modifier),
    Unsecure(Seq<Seq<char>>),
    IfOpen(Seq<Seq<char>>),
    ElseTag,
    IfClose,
    UnlessOpen(Seq<Seq<char>>),
    UnlessClose,
    EachOpen(Seq<Seq<char>>, Seq<char>),
    EachClose,
    Include(Seq<char>, Seq<(Seq<char>, Seq<Seq<char>>)>),
}

/// `WS+ PATH WS?` (the rest of `if`, `unless`, `unsecure`).
pub open spec fn spaced_path(cs: Seq<char>, i: int) -> Option<Seq<Seq<char>>> {
    match ws_plus(cs, i) {
        None => None,
        Some(a) => match parse_path(cs, a) {
            None => None,
            Some((p, e)) => if ws_opt(cs, e) >= cs.len() { Some(p) } else { None },
        },
    }
}

/// `WS+ PATH WS+ "as" WS+ IDENT WS?` (the rest of `each`).
pub open spec fn each_tail(cs: Seq<char>, i: int) -> Option<(Seq<Seq<char>>, Seq<char>)> {
    match ws_plus(cs, i) {
        None => None,
        Some(a) => match parse_path(cs, a) {
            None => None,
            Some((p, e)) => match ws_plus(cs, e) {
                None => None,
                Some(b) => {
                    let w = word_end(cs, b);
                    if cs.subrange(b, w) =~= seq!['a', 's'] {
                        match ws_plus(cs, w) {
                            None => None,
                            Some(c) => {
                                let ne = word_end(cs, c);
                                let name = cs.subrange(c, ne);
                                if is_ident(name) && ws_opt(cs, ne) >= cs.len() {
                                    Some((p, name))
                                } else {
                                    None
                                }
                            },
                        }
                    } else {
                        None
                    }
                },
            },
        },
    }
}

/// `WS+ NAME INCLUDE_ARGS? WS?` (the rest of `include`).
pub open spec fn include_tail(cs: Seq<char>, i: int) -> Option<STag> {
    match ws_plus(cs, i) {
        None => None,
        Some(a) => match parse_include_name(cs, a) {
            None => None,
            Some((name, e)) => match parse_include_args(cs, e, (cs.len() - e + 1) as nat) {
                None => None,
                Some((args, e2)) => {
                    if ws_opt(cs, e2) < cs.len() || !keys_distinct(args) {
                        None
                    } else {
                        Some(STag::Include(name, args))
                    }
                },
            },
        },
    }
}

/// `VAR ::= WS? PATH MODIFIER? WS?`.
pub open spec fn var_tag(cs: Seq<char>) -> Option<STag> {
    match parse_path(cs, ws_opt(cs, 0)) {
        None => None,
        Some((p, e)) => {
            let m = if e < cs.len() && cs[e] == '?' {
                Modifier::Nullable
            } else if e < cs.len() && cs[e] == '!' {
                Modifier::Required
            } else {
                Modifier::None
            };
            let e2 = if m == Modifier::None { e } else { e + 1 };
            if ws_opt(cs, e2) >= cs.len() { Some(STag::Var(p, m)) } else { None }
        },
    }
}

pub open spec fn parse_tag(cs: Seq<char>) -> Option<STag> {
    if cs.len() > 0 && cs[0] == '#' {
        let a = ws_opt(cs, 1);
        let w = word_end(cs, a);
        let word = cs.subrange(a, w);
        if word =~= seq!['i', 'f'] {
            match spaced_path(cs, w) { Some(p) => Some(STag::IfOpen(p)), None => None }
        } else if word =~= seq!['u', 'n', 'l', 'e', 's', 's'] {
            match spaced_path(cs, w) { Some(p) => Some(STag::UnlessOpen(p)), None => None }
        } else if word =~= seq!['e', 'l', 's', 'e'] {
            if ws_opt(cs, w) >= cs.len() { Some(STag::ElseTag) } else { None }
        } else if word =~= seq!['e', 'a', 'c', 'h'] {
            match each_tail(cs, w) { Some((p, n)) => Some(STag::EachOpen(p, n)), None => None }
        } else {
            None
        }
    } else if cs.len() > 0 && cs[0] == '/' {
        let a = ws_opt(cs, 1);
        let w = word_end(cs, a);
        let word = cs.subrange(a, w);
        if ws_opt(cs, w) < cs.len() {
            None
        } else if word =~= seq!['i', 'f'] {
            Some(STag::IfClose)
        } else if word =~= seq!['u', 'n', 'l', 'e', 's', 's'] {
            Some(STag::UnlessClose)
        } else if word =~= seq!['e', 'a', 'c', 'h'] {
            Some(STag::EachClose)
        } else {
            None
        }
    } else if cs.len() > 0 && cs[0] == '!' {
        let w = word_end(cs, 1);
        let word = cs.subrange(1, w);
        if word =~= seq!['u', 'n', 's', 'e', 'c', 'u', 'r', 'e'] {
            match spaced_path(cs, w) { Some(p) => Some(STag::Unsecure(p)), None => None }
        } else if word =~= seq!['i', 'n', 'c', 'l', 'u', 'd', 'e'] {
            include_tail(cs, w)
        } else {
            None
        }
    } else {
        var_tag(cs)
    }
}

// ---------------------------------------------------------------- exec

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

/// `split_on(cs[i..e], c)`.
pub fn split_exec(cs: &Vec<char>, i: usize, e: usize, c: char) -> (r: Vec<Vec<char>>)
    requires i <= e <= cs@.len(),
    ensures vview(r@) == split_on(cs@.subrange(i as int, e as int), c),
{
    let ghost sub = cs@.subrange(i as int, e as int);
    let mut cur: Vec<char> = Vec::new();
    let mut done: Vec<Vec<char>> = Vec::new();
    let mut k = i;
    proof { assert(vview(done@) =~= Seq::<Seq<char>>::empty()); }
    while k < e
        invariant
            i <= k <= e <= cs@.len(),
            sub == cs@.subrange(i as int, e as int),
            split_acc(sub, c, (k - i) as int, cur@, vview(done@)) == split_on(sub, c),
        decreases e - k,
    {
        proof {
            reveal_with_fuel(split_acc, 2);
            assert(sub[(k - i) as int] == cs@[k as int]);
        }
        let x = cs[k];
        if x == c {
            let ghost before = vview(done@);
            let finished = cur;
            done.push(finished);
            cur = Vec::new();
            proof { assert(vview(done@) =~= before.push(finished@)); }
        } else {
            cur.push(x);
        }
        k += 1;
    }
    proof { reveal_with_fuel(split_acc, 2); }
    let ghost before = vview(done@);
    let last = cur;
    done.push(last);
    proof { assert(vview(done@) =~= before.push(last@)); }
    done
}

/// The end of the run of path characters (`IDENT` characters and `.`).
pub fn path_run_end(cs: &Vec<char>, i: usize) -> (r: usize)
    requires i <= cs@.len(),
    ensures
        r == skip_while(cs@, i as int, |c: char| is_id_char(c) || c == '.'),
        i <= r <= cs@.len(),
{
    let mut k = i;
    while k < cs.len() && (is_id_char_exec(cs[k]) || cs[k] == '.')
        invariant
            i <= k <= cs@.len(),
            skip_while(cs@, i as int, |c: char| is_id_char(c) || c == '.')
                == skip_while(cs@, k as int, |c: char| is_id_char(c) || c == '.'),
        decreases cs@.len() - k,
    {
        k += 1;
    }
    k
}

/// `parse_path`.
pub fn parse_path_exec(cs: &Vec<char>, i: usize) -> (r: Option<(Vec<Vec<char>>, usize)>)
    requires i <= cs@.len(),
    ensures
        match r {
            Some((segs, e)) => parse_path(cs@, i as int) == Some((vview(segs@), e as int))
                && e <= cs@.len(),
            None => parse_path(cs@, i as int) is None,
        },
{
    let e = path_run_end(cs, i);
    if e <= i {
        return None;
    }
    let segs = split_exec(cs, i, e, '.');
    let mut k = 0;
    while k < segs.len()
        invariant
            0 <= k <= segs@.len(),
            i < e <= cs@.len(),
            vview(segs@) == split_on(cs@.subrange(i as int, e as int), '.'),
            e == skip_while(cs@, i as int, |c: char| is_id_char(c) || c == '.'),
            forall|m: int| 0 <= m < k ==> #[trigger] is_ident(segs@[m]@),
        decreases segs@.len() - k,
    {
        if !is_ident_exec(&segs[k]) {
            proof {
                let sp = split_on(cs@.subrange(i as int, e as int), '.');
                assert(vview(segs@) == sp);
                assert(!is_ident(sp[k as int]));
                assert(!(forall|m: int| 0 <= m < sp.len() ==> #[trigger] is_ident(sp[m])));
            }
            return None;
        }
        k += 1;
    }
    proof {
        let sp = split_on(cs@.subrange(i as int, e as int), '.');
        assert(vview(segs@) == sp);
        assert(forall|m: int| 0 <= m < sp.len() ==> #[trigger] is_ident(sp[m]));
    }
    Some((segs, e))
}

/// The end of the run of name characters (`IDENT` characters and `/`).
pub fn name_run_end(cs: &Vec<char>, i: usize) -> (r: usize)
    requires i <= cs@.len(),
    ensures
        r == skip_while(cs@, i as int, |c: char| is_id_char(c) || c == '/'),
        i <= r <= cs@.len(),
{
    let mut k = i;
    while k < cs.len() && (is_id_char_exec(cs[k]) || cs[k] == '/')
        invariant
            i <= k <= cs@.len(),
            skip_while(cs@, i as int, |c: char| is_id_char(c) || c == '/')
                == skip_while(cs@, k as int, |c: char| is_id_char(c) || c == '/'),
        decreases cs@.len() - k,
    {
        k += 1;
    }
    k
}

/// `parse_include_name`.
pub fn parse_include_name_exec(cs: &Vec<char>, i: usize) -> (r: Option<(Vec<char>, usize)>)
    requires i <= cs@.len(),
    ensures
        match r {
            Some((name, e)) => parse_include_name(cs@, i as int) == Some((name@, e as int))
                && e <= cs@.len(),
            None => parse_include_name(cs@, i as int) is None,
        },
{
    let e = name_run_end(cs, i);
    if e <= i {
        return None;
    }
    let parts = split_exec(cs, i, e, '/');
    if parts.len() < 2 || parts[0].len() != 0 {
        return None;
    }
    let mut k = 1;
    while k < parts.len()
        invariant
            1 <= k <= parts@.len(),
            parts@.len() >= 2,
            i < e <= cs@.len(),
            vview(parts@) == split_on(cs@.subrange(i as int, e as int), '/'),
            e == skip_while(cs@, i as int, |c: char| is_id_char(c) || c == '/'),
            forall|m: int| 1 <= m < k ==> #[trigger] is_name_seg(parts@[m]@),
        decreases parts@.len() - k,
    {
        if !is_name_seg_exec(&parts[k]) {
            proof {
                let sp = split_on(cs@.subrange(i as int, e as int), '/');
                assert(vview(parts@) == sp);
                assert(!is_name_seg(sp[k as int]));
            }
            return None;
        }
        k += 1;
    }
    let name = vec_of(cs, i, e);
    proof {
        let sp = split_on(cs@.subrange(i as int, e as int), '/');
        assert(vview(parts@) == sp);
        assert(sp[0].len() == 0);
        assert(forall|m: int| 1 <= m < sp.len() ==> #[trigger] is_name_seg(sp[m]));
    }
    Some((name, e))
}

/// The arguments of an `include`, as the executable code holds them.
pub open spec fn aview(vs: Seq<(Vec<char>, Vec<Vec<char>>)>) -> Seq<(Seq<char>, Seq<Seq<char>>)> {
    Seq::new(vs.len(), |k: int| (vs[k].0@, vview(vs[k].1@)))
}

/// `parse_include_arg`.
pub fn parse_include_arg_exec(cs: &Vec<char>, i: usize)
    -> (r: Option<((Vec<char>, Vec<Vec<char>>), usize)>)
    requires i <= cs@.len(),
    ensures
        match r {
            Some(((k, p), e)) => parse_include_arg(cs@, i as int)
                == Some(((k@, vview(p@)), e as int)) && i < e <= cs@.len(),
            None => parse_include_arg(cs@, i as int) is None,
        },
{
    let e1 = word_end_exec(cs, i);
    if e1 <= i {
        return None;
    }
    let key = vec_of(cs, i, e1);
    if !is_ident_exec(&key) {
        return None;
    }
    let j = ws_opt_exec(cs, e1);
    if j < cs.len() && cs[j] == '=' {
        let after = ws_opt_exec(cs, j + 1);
        match parse_path_exec(cs, after) {
            Some((p, e)) => {
                proof {
                    // the path run is nonempty, so the argument ends after `i`
                    assert(e > after);
                    assert(after >= j + 1);
                    assert(j >= e1);
                }
                Some(((key, p), e))
            }
            None => None,
        }
    } else {
        None
    }
}

/// `parse_include_args`, with the same fuel as the specification.
pub fn parse_include_args_exec(cs: &Vec<char>, i: usize, fuel: usize)
    -> (r: Option<(Vec<(Vec<char>, Vec<Vec<char>>)>, usize)>)
    requires i <= cs@.len(),
    ensures
        match r {
            Some((args, e)) => parse_include_args(cs@, i as int, fuel as nat)
                == Some((aview(args@), e as int)) && i <= e <= cs@.len(),
            None => parse_include_args(cs@, i as int, fuel as nat) is None,
        },
    decreases fuel,
{
    if fuel == 0 || i >= cs.len() || !is_ws_exec(cs[i]) {
        let empty: Vec<(Vec<char>, Vec<Vec<char>>)> = Vec::new();
        proof { assert(aview(empty@) =~= Seq::<(Seq<char>, Seq<Seq<char>>)>::empty()); }
        return Some((empty, i));
    }
    let r = ws_opt_exec(cs, i);
    if r >= cs.len() {
        let empty: Vec<(Vec<char>, Vec<Vec<char>>)> = Vec::new();
        proof { assert(aview(empty@) =~= Seq::<(Seq<char>, Seq<Seq<char>>)>::empty()); }
        return Some((empty, i));
    }
    match parse_include_arg_exec(cs, r) {
        None => None,
        Some((kv, i2)) => {
            match parse_include_args_exec(cs, i2, fuel - 1) {
                None => None,
                Some((mut rest, i3)) => {
                    let ghost kvv = (kv.0@, vview(kv.1@));
                    let ghost rest_view = aview(rest@);
                    let mut v: Vec<(Vec<char>, Vec<Vec<char>>)> = Vec::new();
                    v.push(kv);
                    v.append(&mut rest);
                    proof {
                        assert(aview(v@) =~= seq![kvv] + rest_view);
                    }
                    Some((v, i3))
                }
            }
        }
    }
}

pub fn vec_eq(a: &Vec<char>, b: &Vec<char>) -> (r: bool)
    ensures r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut k = 0;
    while k < a.len()
        invariant
            k <= a@.len(),
            a@.len() == b@.len(),
            forall|m: int| 0 <= m < k ==> a@[m] == b@[m],
        decreases a@.len() - k,
    {
        if a[k] != b[k] {
            proof { assert(a@ != b@); }
            return false;
        }
        k += 1;
    }
    proof { assert(a@ =~= b@); }
    true
}

/// `keys_distinct`.
pub fn keys_distinct_exec(args: &Vec<(Vec<char>, Vec<Vec<char>>)>) -> (r: bool)
    ensures r == keys_distinct(aview(args@)),
{
    let mut a = 0;
    while a < args.len()
        invariant
            a <= args@.len(),
            forall|x: int, y: int| 0 <= x < y < args@.len() && x < a
                ==> (#[trigger] args@[x]).0@ != (#[trigger] args@[y]).0@,
        decreases args@.len() - a,
    {
        let mut b = a + 1;
        while b < args.len()
            invariant
                a < args@.len(),
                a + 1 <= b <= args@.len(),
                forall|x: int, y: int| 0 <= x < y < args@.len() && x < a
                    ==> (#[trigger] args@[x]).0@ != (#[trigger] args@[y]).0@,
                forall|y: int| a < y < b ==> args@[a as int].0@ != (#[trigger] args@[y]).0@,
            decreases args@.len() - b,
        {
            if vec_eq(&args[a].0, &args[b].0) {
                proof {
                    let av = aview(args@);
                    assert(av[a as int].0 == av[b as int].0);
                    assert(!keys_distinct(av));
                }
                return false;
            }
            b += 1;
        }
        a += 1;
    }
    proof {
        let av = aview(args@);
        assert(forall|x: int, y: int| 0 <= x < y < av.len() ==> (#[trigger] av[x]).0 != (#[trigger] av[y]).0);
    }
    true
}

/// The tag, as the executable code holds it.
pub enum ETag {
    Var(Vec<Vec<char>>, Modifier),
    Unsecure(Vec<Vec<char>>),
    IfOpen(Vec<Vec<char>>),
    ElseTag,
    IfClose,
    UnlessOpen(Vec<Vec<char>>),
    UnlessClose,
    EachOpen(Vec<Vec<char>>, Vec<char>),
    EachClose,
    Include(Vec<char>, Vec<(Vec<char>, Vec<Vec<char>>)>),
}

pub open spec fn view_tag(t: ETag) -> STag {
    match t {
        ETag::Var(p, m) => STag::Var(vview(p@), m),
        ETag::Unsecure(p) => STag::Unsecure(vview(p@)),
        ETag::IfOpen(p) => STag::IfOpen(vview(p@)),
        ETag::ElseTag => STag::ElseTag,
        ETag::IfClose => STag::IfClose,
        ETag::UnlessOpen(p) => STag::UnlessOpen(vview(p@)),
        ETag::UnlessClose => STag::UnlessClose,
        ETag::EachOpen(p, n) => STag::EachOpen(vview(p@), n@),
        ETag::EachClose => STag::EachClose,
        ETag::Include(n, a) => STag::Include(n@, aview(a@)),
    }
}

pub open spec fn view_otag(t: Option<ETag>) -> Option<STag> {
    match t {
        Some(x) => Some(view_tag(x)),
        None => None,
    }
}

/// `spaced_path`.
pub fn spaced_path_exec(cs: &Vec<char>, i: usize) -> (r: Option<Vec<Vec<char>>>)
    requires i <= cs@.len(),
    ensures
        match r {
            Some(p) => spaced_path(cs@, i as int) == Some(vview(p@)),
            None => spaced_path(cs@, i as int) is None,
        },
{
    match ws_plus_exec(cs, i) {
        None => None,
        Some(a) => match parse_path_exec(cs, a) {
            None => None,
            Some((p, e)) => {
                if ws_opt_exec(cs, e) >= cs.len() { Some(p) } else { None }
            }
        },
    }
}

/// `each_tail`.
pub fn each_tail_exec(cs: &Vec<char>, i: usize) -> (r: Option<(Vec<Vec<char>>, Vec<char>)>)
    requires i <= cs@.len(),
    ensures
        match r {
            Some((p, n)) => each_tail(cs@, i as int) == Some((vview(p@), n@)),
            None => each_tail(cs@, i as int) is None,
        },
{
    let a = match ws_plus_exec(cs, i) { Some(a) => a, None => return None };
    let (p, e) = match parse_path_exec(cs, a) { Some(x) => x, None => return None };
    let b = match ws_plus_exec(cs, e) { Some(b) => b, None => return None };
    let w = word_end_exec(cs, b);
    if !eq_lit(cs, b, w, &['a', 's']) {
        return None;
    }
    let c = match ws_plus_exec(cs, w) { Some(c) => c, None => return None };
    let ne = word_end_exec(cs, c);
    let name = vec_of(cs, c, ne);
    if is_ident_exec(&name) && ws_opt_exec(cs, ne) >= cs.len() {
        Some((p, name))
    } else {
        None
    }
}

/// `include_tail`.
pub fn include_tail_exec(cs: &Vec<char>, i: usize) -> (r: Option<ETag>)
    requires i <= cs@.len(),
    ensures view_otag(r) == include_tail(cs@, i as int),
{
    let a = match ws_plus_exec(cs, i) { Some(a) => a, None => return None };
    let (name, e) = match parse_include_name_exec(cs, a) { Some(x) => x, None => return None };
    let (args, e2) = match parse_include_args_exec(cs, e, cs.len() - e + 1) {
        Some(x) => x,
        None => return None,
    };
    if ws_opt_exec(cs, e2) < cs.len() || !keys_distinct_exec(&args) {
        None
    } else {
        Some(ETag::Include(name, args))
    }
}

/// `var_tag`.
pub fn var_tag_exec(cs: &Vec<char>) -> (r: Option<ETag>)
    ensures view_otag(r) == var_tag(cs@),
{
    let s = ws_opt_exec(cs, 0);
    let (p, e) = match parse_path_exec(cs, s) { Some(x) => x, None => return None };
    let m = if e < cs.len() && cs[e] == '?' {
        Modifier::Nullable
    } else if e < cs.len() && cs[e] == '!' {
        Modifier::Required
    } else {
        Modifier::None
    };
    let e2 = if matches!(m, Modifier::None) { e } else { e + 1 };
    if ws_opt_exec(cs, e2) >= cs.len() { Some(ETag::Var(p, m)) } else { None }
}

/// `parse_tag`.
pub fn parse_tag_exec(cs: &Vec<char>) -> (r: Option<ETag>)
    ensures view_otag(r) == parse_tag(cs@),
{
    if cs.len() > 0 && cs[0] == '#' {
        let a = ws_opt_exec(cs, 1);
        let w = word_end_exec(cs, a);
        if eq_lit(cs, a, w, &['i', 'f']) {
            match spaced_path_exec(cs, w) { Some(p) => Some(ETag::IfOpen(p)), None => None }
        } else if eq_lit(cs, a, w, &['u', 'n', 'l', 'e', 's', 's']) {
            match spaced_path_exec(cs, w) { Some(p) => Some(ETag::UnlessOpen(p)), None => None }
        } else if eq_lit(cs, a, w, &['e', 'l', 's', 'e']) {
            if ws_opt_exec(cs, w) >= cs.len() { Some(ETag::ElseTag) } else { None }
        } else if eq_lit(cs, a, w, &['e', 'a', 'c', 'h']) {
            match each_tail_exec(cs, w) { Some((p, n)) => Some(ETag::EachOpen(p, n)), None => None }
        } else {
            None
        }
    } else if cs.len() > 0 && cs[0] == '/' {
        let a = ws_opt_exec(cs, 1);
        let w = word_end_exec(cs, a);
        if ws_opt_exec(cs, w) < cs.len() {
            None
        } else if eq_lit(cs, a, w, &['i', 'f']) {
            Some(ETag::IfClose)
        } else if eq_lit(cs, a, w, &['u', 'n', 'l', 'e', 's', 's']) {
            Some(ETag::UnlessClose)
        } else if eq_lit(cs, a, w, &['e', 'a', 'c', 'h']) {
            Some(ETag::EachClose)
        } else {
            None
        }
    } else if cs.len() > 0 && cs[0] == '!' {
        let w = word_end_exec(cs, 1);
        if eq_lit(cs, 1, w, &['u', 'n', 's', 'e', 'c', 'u', 'r', 'e']) {
            match spaced_path_exec(cs, w) { Some(p) => Some(ETag::Unsecure(p)), None => None }
        } else if eq_lit(cs, 1, w, &['i', 'n', 'c', 'l', 'u', 'd', 'e']) {
            include_tail_exec(cs, w)
        } else {
            None
        }
    } else {
        var_tag_exec(cs)
    }
}

} // verus!
