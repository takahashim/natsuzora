//! Matching `if`/`unless`/`each` blocks and building the tree
//! (`PState` and `parse` in `formal/Natsuzora/Parser.lean`).

use crate::tag::*;
use crate::trim::*;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

// ---------------------------------------------------------------- spec

/// A list of nodes, in order, as a `SNodes`.
pub open spec fn to_snodes(ns: Seq<SNode>) -> SNodes
    decreases ns.len(),
{
    if ns.len() == 0 {
        SNodes::Nil
    } else {
        SNodes::Cons(Box::new(ns[0]), Box::new(to_snodes(ns.skip(1))))
    }
}

pub ghost enum FKind {
    IfK(Seq<Seq<char>>),
    UnlessK(Seq<Seq<char>>),
    EachK(Seq<Seq<char>>, Seq<char>),
}

/// An open block: its kind, the nodes of the clause being read, and, after
/// an `else`, the `then` clause.
pub ghost struct Frame {
    pub kind: FKind,
    pub cur: Seq<SNode>,
    pub then_part: Option<Seq<SNode>>,
}

pub ghost struct PSt {
    pub top: Seq<SNode>,
    /// The innermost open block is last.
    pub stack: Seq<Frame>,
}

/// `PState.add`: the node goes to the innermost open block, or to the top.
pub open spec fn st_add(st: PSt, n: SNode) -> PSt {
    if st.stack.len() == 0 {
        PSt { top: st.top.push(n), stack: st.stack }
    } else {
        let f = st.stack[st.stack.len() - 1];
        PSt {
            top: st.top,
            stack: st.stack.drop_last().push(Frame { cur: f.cur.push(n), ..f }),
        }
    }
}

/// `PState.step` for a tag that is already parsed.
pub open spec fn tag_step(st: PSt, tag: STag) -> Option<PSt> {
    match tag {
        STag::Var(p, m) => Some(st_add(st, SNode::Var(p, m))),
        STag::Unsecure(p) => Some(st_add(st, SNode::Unsecure(p))),
        STag::Include(name, args) => Some(st_add(st, SNode::Include(name, args))),
        STag::IfOpen(p) => Some(PSt {
            top: st.top,
            stack: st.stack.push(Frame { kind: FKind::IfK(p), cur: Seq::empty(), then_part: None }),
        }),
        STag::UnlessOpen(p) => Some(PSt {
            top: st.top,
            stack: st.stack.push(Frame { kind: FKind::UnlessK(p), cur: Seq::empty(), then_part: None }),
        }),
        STag::EachOpen(p, name) => Some(PSt {
            top: st.top,
            stack: st.stack.push(Frame { kind: FKind::EachK(p, name), cur: Seq::empty(), then_part: None }),
        }),
        STag::ElseTag => {
            if st.stack.len() == 0 {
                None
            } else {
                let f = st.stack[st.stack.len() - 1];
                match (f.kind, f.then_part) {
                    (FKind::IfK(p), None) => Some(PSt {
                        top: st.top,
                        stack: st.stack.drop_last().push(Frame {
                            kind: FKind::IfK(p),
                            cur: Seq::empty(),
                            then_part: Some(f.cur),
                        }),
                    }),
                    _ => None,
                }
            }
        },
        STag::IfClose => {
            if st.stack.len() == 0 {
                None
            } else {
                let f = st.stack[st.stack.len() - 1];
                let rest = PSt { top: st.top, stack: st.stack.drop_last() };
                match f.kind {
                    FKind::IfK(p) => match f.then_part {
                        None => Some(st_add(rest, SNode::If(p, Box::new(to_snodes(f.cur)), None))),
                        Some(t) => Some(st_add(
                            rest,
                            SNode::If(p, Box::new(to_snodes(t)), Some(Box::new(to_snodes(f.cur)))),
                        )),
                    },
                    _ => None,
                }
            }
        },
        STag::UnlessClose => {
            if st.stack.len() == 0 {
                None
            } else {
                let f = st.stack[st.stack.len() - 1];
                let rest = PSt { top: st.top, stack: st.stack.drop_last() };
                match f.kind {
                    FKind::UnlessK(p) => Some(st_add(rest, SNode::Unless(p, Box::new(to_snodes(f.cur))))),
                    _ => None,
                }
            }
        },
        STag::EachClose => {
            if st.stack.len() == 0 {
                None
            } else {
                let f = st.stack[st.stack.len() - 1];
                let rest = PSt { top: st.top, stack: st.stack.drop_last() };
                match f.kind {
                    FKind::EachK(p, name) => Some(st_add(
                        rest,
                        SNode::Each(p, name, Box::new(to_snodes(f.cur))),
                    )),
                    _ => None,
                }
            }
        },
    }
}

pub open spec fn item_step(st: PSt, it: SItem) -> Option<PSt> {
    match it {
        SItem::Text(s) => Some(st_add(st, SNode::Text(s))),
        SItem::Tag(inner) => match parse_tag(inner) {
            None => None,
            Some(tag) => tag_step(st, tag),
        },
    }
}

pub open spec fn parse_from(items: Seq<SItem>, i: int, st: PSt) -> Option<PSt>
    decreases items.len() - i,
{
    if i < 0 || i >= items.len() {
        Some(st)
    } else {
        match item_step(st, items[i]) {
            None => None,
            Some(st2) => parse_from(items, i + 1, st2),
        }
    }
}

/// `parse`: the tree, if every block is closed.
pub open spec fn parse_items(items: Seq<SItem>) -> Option<SNodes> {
    match parse_from(items, 0, PSt { top: Seq::empty(), stack: Seq::empty() }) {
        Some(st) => if st.stack.len() == 0 { Some(to_snodes(st.top)) } else { None },
        None => None,
    }
}

// ---------------------------------------------------------------- exec

pub open spec fn nview(v: Seq<Node>) -> Seq<SNode> {
    Seq::new(v.len(), |k: int| view_node(v[k]))
}

pub enum EKind {
    IfK(Vec<String>),
    UnlessK(Vec<String>),
    EachK(Vec<String>, String),
}

pub struct EFrame {
    pub kind: EKind,
    pub cur: Vec<Node>,
    pub then_part: Option<Vec<Node>>,
}

pub open spec fn kview(k: EKind) -> FKind {
    match k {
        EKind::IfK(p) => FKind::IfK(view_path(p@)),
        EKind::UnlessK(p) => FKind::UnlessK(view_path(p@)),
        EKind::EachK(p, n) => FKind::EachK(view_path(p@), n@),
    }
}

pub open spec fn fview(f: EFrame) -> Frame {
    Frame {
        kind: kview(f.kind),
        cur: nview(f.cur@),
        then_part: match f.then_part {
            Some(t) => Some(nview(t@)),
            None => None,
        },
    }
}

pub open spec fn fsview(fs: Seq<EFrame>) -> Seq<Frame> {
    Seq::new(fs.len(), |k: int| fview(fs[k]))
}

pub open spec fn pst_of(top: Seq<Node>, stack: Seq<EFrame>) -> PSt {
    PSt { top: nview(top), stack: fsview(stack) }
}

/// The characters as a `String`.
///
/// **Trusted.** The body is the standard library's `collect` of the
/// characters into a `String`, whose characters are those it was given.
#[verifier::external_body]
pub fn string_of_vec(v: &Vec<char>) -> (s: String)
    ensures s@ == v@,
{
    v.iter().collect()
}

/// A path of character vectors as a path of strings.
pub fn strings_of(vv: &Vec<Vec<char>>) -> (r: Vec<String>)
    ensures view_path(r@) == vview(vv@),
{
    let mut r: Vec<String> = Vec::new();
    let mut k = 0;
    proof { assert(view_path(r@) =~= Seq::<Seq<char>>::empty()); }
    while k < vv.len()
        invariant
            k <= vv@.len(),
            view_path(r@) == vview(vv@.subrange(0, k as int)),
        decreases vv@.len() - k,
    {
        let s = string_of_vec(&vv[k]);
        let ghost before = view_path(r@);
        r.push(s);
        proof {
            assert(vview(vv@.subrange(0, k as int + 1)) =~= vview(vv@.subrange(0, k as int)).push(vv@[k as int]@));
            assert(view_path(r@) =~= before.push(s@));
        }
        k += 1;
    }
    proof { assert(vv@.subrange(0, vv@.len() as int) =~= vv@); }
    r
}

/// The arguments of an `include` with their names and paths as strings.
pub fn args_of(a: &Vec<(Vec<char>, Vec<Vec<char>>)>) -> (r: Vec<(String, Vec<String>)>)
    ensures view_args(r@) == aview(a@),
{
    let mut r: Vec<(String, Vec<String>)> = Vec::new();
    let mut k = 0;
    proof { assert(view_args(r@) =~= Seq::<(Seq<char>, Seq<Seq<char>>)>::empty()); }
    while k < a.len()
        invariant
            k <= a@.len(),
            view_args(r@) == aview(a@.subrange(0, k as int)),
        decreases a@.len() - k,
    {
        let name = string_of_vec(&a[k].0);
        let path = strings_of(&a[k].1);
        let ghost before = view_args(r@);
        r.push((name, path));
        proof {
            assert(aview(a@.subrange(0, k as int + 1)) =~= aview(a@.subrange(0, k as int)).push((a@[k as int].0@, vview(a@[k as int].1@))));
            assert(view_args(r@) =~= before.push((name@, view_path(path@))));
        }
        k += 1;
    }
    proof { assert(a@.subrange(0, a@.len() as int) =~= a@); }
    r
}

/// The nodes of `v` as a list, in order.
pub fn list_of(v: Vec<Node>) -> (r: Nodes)
    ensures view_nodes(r) == to_snodes(nview(v@)),
{
    let mut v = v;
    let ghost all = nview(v@);
    let mut acc = Nodes::Nil;
    proof { assert(all.skip(all.len() as int) =~= Seq::<SNode>::empty()); }
    while v.len() > 0
        invariant
            v@.len() <= all.len(),
            nview(v@) =~= all.subrange(0, v@.len() as int),
            view_nodes(acc) == to_snodes(all.skip(v@.len() as int)),
        decreases v@.len(),
    {
        let ghost before = v@;
        let n = v.pop().unwrap();
        let ghost k = before.len() - 1;
        proof {
            assert(nview(before)[k] == view_node(n));
            assert(all[k] == view_node(n));
            assert(all.skip(k).skip(1) =~= all.skip(k + 1));
            assert(all.skip(k)[0] == all[k]);
            assert(nview(v@) =~= all.subrange(0, k));
        }
        acc = Nodes::Cons(Box::new(n), Box::new(acc));
    }
    proof { assert(all.skip(0) =~= all); assert(nview(v@) =~= Seq::<SNode>::empty()); }
    acc
}

pub fn add_exec(top: &mut Vec<Node>, stack: &mut Vec<EFrame>, n: Node)
    ensures
        pst_of(final(top)@, final(stack)@)
            == st_add(pst_of(old(top)@, old(stack)@), view_node(n)),
{
    let ghost vn = view_node(n);
    if stack.len() == 0 {
        top.push(n);
        proof {
            assert(nview(top@) =~= nview(old(top)@).push(vn));
        }
    } else {
        let ghost before_stack = fsview(stack@);
        let mut f = stack.pop().unwrap();
        let ghost fv = fview(f);
        f.cur.push(n);
        proof {
            assert(nview(f.cur@) =~= fv.cur.push(vn));
        }
        stack.push(f);
        proof {
            let last = before_stack[before_stack.len() - 1];
            assert(last == fv);
            assert(fsview(stack@) =~= before_stack.drop_last().push(Frame { cur: fv.cur.push(vn), ..fv }));
        }
    }
}

/// `tag_step`, in place. On `false` the state is unspecified.
pub fn tag_step_exec(top: &mut Vec<Node>, stack: &mut Vec<EFrame>, tag: ETag) -> (ok: bool)
    ensures
        ok ==> tag_step(pst_of(old(top)@, old(stack)@), view_tag(tag))
            == Some(pst_of(final(top)@, final(stack)@)),
        !ok ==> tag_step(pst_of(old(top)@, old(stack)@), view_tag(tag)) is None,
{
    match tag {
        ETag::Var(p, m) => {
            let ps = strings_of(&p);
            add_exec(top, stack, Node::Var(ps, m));
            true
        }
        ETag::Unsecure(p) => {
            let ps = strings_of(&p);
            add_exec(top, stack, Node::Unsecure(ps));
            true
        }
        ETag::Include(name, args) => {
            let n = string_of_vec(&name);
            let a = args_of(&args);
            add_exec(top, stack, Node::Include(n, a));
            true
        }
        ETag::IfOpen(p) => {
            let ps = strings_of(&p);
            let ghost pv = view_path(ps@);
            stack.push(EFrame { kind: EKind::IfK(ps), cur: Vec::new(), then_part: None });
            proof {
                let old_s = fsview(old(stack)@);
                assert(nview(Seq::<Node>::empty()) =~= Seq::<SNode>::empty());
                assert(fsview(stack@) =~= old_s.push(Frame {
                    kind: FKind::IfK(pv),
                    cur: Seq::empty(),
                    then_part: None,
                }));
            }
            true
        }
        ETag::UnlessOpen(p) => {
            let ps = strings_of(&p);
            let ghost pv = view_path(ps@);
            stack.push(EFrame { kind: EKind::UnlessK(ps), cur: Vec::new(), then_part: None });
            proof {
                let old_s = fsview(old(stack)@);
                assert(nview(Seq::<Node>::empty()) =~= Seq::<SNode>::empty());
                assert(fsview(stack@) =~= old_s.push(Frame {
                    kind: FKind::UnlessK(pv),
                    cur: Seq::empty(),
                    then_part: None,
                }));
            }
            true
        }
        ETag::EachOpen(p, name) => {
            let ps = strings_of(&p);
            let n = string_of_vec(&name);
            stack.push(EFrame { kind: EKind::EachK(ps, n), cur: Vec::new(), then_part: None });
            proof {
                let old_s = fsview(old(stack)@);
                assert(nview(Seq::<Node>::empty()) =~= Seq::<SNode>::empty());
                assert(fsview(stack@) =~= old_s.push(Frame {
                    kind: FKind::EachK(vview(p@), name@),
                    cur: Seq::empty(),
                    then_part: None,
                }));
            }
            true
        }
        ETag::ElseTag => {
            if stack.len() == 0 {
                return false;
            }
            let ghost old_s = fsview(stack@);
            let f = stack.pop().unwrap();
            let ghost fv = fview(f);
            match f.kind {
                EKind::IfK(p) => match f.then_part {
                    None => {
                        let ghost pv = view_path(p@);
                        let nf = EFrame { kind: EKind::IfK(p), cur: Vec::new(), then_part: Some(f.cur) };
                        stack.push(nf);
                        proof {
                            assert(nview(Seq::<Node>::empty()) =~= Seq::<SNode>::empty());
                            assert(old_s[old_s.len() - 1] == fv);
                            assert(fsview(stack@) =~= old_s.drop_last().push(Frame {
                                kind: FKind::IfK(pv),
                                cur: Seq::empty(),
                                then_part: Some(fv.cur),
                            }));
                        }
                        true
                    }
                    Some(_) => false,
                },
                _ => false,
            }
        }
        ETag::IfClose => {
            if stack.len() == 0 {
                return false;
            }
            let ghost old_s = fsview(stack@);
            let f = stack.pop().unwrap();
            proof { assert(old_s[old_s.len() - 1] == fview(f)); }
            match f.kind {
                EKind::IfK(p) => match f.then_part {
                    None => {
                        let node = Node::If(p, Box::new(list_of(f.cur)), None);
                        proof { assert(fsview(stack@) =~= old_s.drop_last()); }
                        add_exec(top, stack, node);
                        true
                    }
                    Some(t) => {
                        let node = Node::If(p, Box::new(list_of(t)), Some(Box::new(list_of(f.cur))));
                        proof { assert(fsview(stack@) =~= old_s.drop_last()); }
                        add_exec(top, stack, node);
                        true
                    }
                },
                _ => false,
            }
        }
        ETag::UnlessClose => {
            if stack.len() == 0 {
                return false;
            }
            let ghost old_s = fsview(stack@);
            let f = stack.pop().unwrap();
            proof { assert(old_s[old_s.len() - 1] == fview(f)); }
            match f.kind {
                EKind::UnlessK(p) => {
                    let node = Node::Unless(p, Box::new(list_of(f.cur)));
                    proof { assert(fsview(stack@) =~= old_s.drop_last()); }
                    add_exec(top, stack, node);
                    true
                }
                _ => false,
            }
        }
        ETag::EachClose => {
            if stack.len() == 0 {
                return false;
            }
            let ghost old_s = fsview(stack@);
            let f = stack.pop().unwrap();
            proof { assert(old_s[old_s.len() - 1] == fview(f)); }
            match f.kind {
                EKind::EachK(p, name) => {
                    let node = Node::Each(p, name, Box::new(list_of(f.cur)));
                    proof { assert(fsview(stack@) =~= old_s.drop_last()); }
                    add_exec(top, stack, node);
                    true
                }
                _ => false,
            }
        }
    }
}

/// `parse_items`. On a failure the `usize` is the number of the item where it
/// is found: a tag that does not read, or one that does not fit the blocks
/// before it; the number of items if blocks are still open at the end.
pub fn parse_items_exec(items: &Vec<Item>) -> (r: Result<Nodes, usize>)
    ensures
        match r {
            Ok(n) => parse_items(view_items(items@)) == Some(view_nodes(n)),
            Err(_) => parse_items(view_items(items@)) is None,
        },
{
    let mut top: Vec<Node> = Vec::new();
    let mut stack: Vec<EFrame> = Vec::new();
    let ghost vitems = view_items(items@);
    let ghost res = parse_from(vitems, 0, PSt { top: Seq::empty(), stack: Seq::empty() });
    proof {
        assert(nview(top@) =~= Seq::<SNode>::empty());
        assert(fsview(stack@) =~= Seq::<Frame>::empty());
    }
    let mut i = 0;
    while i < items.len()
        invariant
            i <= items@.len(),
            vitems == view_items(items@),
            res == parse_from(vitems, 0, PSt { top: Seq::empty(), stack: Seq::empty() }),
            parse_from(vitems, i as int, pst_of(top@, stack@)) == res,
        decreases items@.len() - i,
    {
        proof { reveal_with_fuel(parse_from, 2); }
        match &items[i] {
            Item::Text(s, _) => {
                let text = string_of_vec(s);
                proof { assert(vitems[i as int] == SItem::Text(s@)); }
                add_exec(&mut top, &mut stack, Node::Text(text));
            }
            Item::Tag(inner, _) => {
                proof { assert(vitems[i as int] == SItem::Tag(inner@)); }
                match parse_tag_exec(inner) {
                    None => {
                        proof { assert(res is None); }
                        return Err(i);
                    }
                    Some(tag) => {
                        let ghost st0 = pst_of(top@, stack@);
                        let ghost vt = view_tag(tag);
                        if !tag_step_exec(&mut top, &mut stack, tag) {
                            proof {
                                assert(tag_step(st0, vt) is None);
                                assert(res is None);
                            }
                            return Err(i);
                        }
                    }
                }
            }
        }
        i += 1;
    }
    proof { reveal_with_fuel(parse_from, 2); }
    if stack.len() == 0 {
        Ok(list_of(top))
    } else {
        Err(items.len())
    }
}

} // verus!
