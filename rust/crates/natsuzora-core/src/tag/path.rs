//! Paths (`a.b.c`) and the pieces of an `include` tag: its name and its
//! `name=path` arguments.

use super::ident::*;
use crate::args::*;
use crate::lex::vec_of;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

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

/// `keys_distinct`.
pub fn keys_distinct_exec(args: &Vec<(Vec<char>, Vec<Vec<char>>)>) -> (r: bool)
    ensures r == keys_distinct(aview(args@)),
{
    let r = distinct_keys(args);
    proof {
        let av = aview(args@);
        if r {
            assert forall|a: int, b: int| 0 <= a < b < av.len() implies (#[trigger] av[a]).0 != (#[trigger] av[b]).0 by {
                assert(args@[a].0.key() != args@[b].0.key());
            }
        } else {
            let (x, y) = choose|x: int, y: int| 0 <= x < y < args@.len() && args@[x].0.key() == args@[y].0.key();
            assert(av[x].0 == av[y].0);
        }
    }
    r
}

} // verus!
