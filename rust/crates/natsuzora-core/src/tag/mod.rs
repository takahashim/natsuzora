//! Reading the inside of a tag (bnf.md, spec.md 2.2, 4.4 to 4.5).
//!
//! The specification is a port of `parseTag` and its helpers in
//! `formal/Natsuzora/Parser.lean`, over a character sequence and a
//! position instead of a list. `ident` reads characters and words, `path`
//! reads paths and `include` arguments, and this module puts them together
//! into a tag.

pub mod ident;
mod path;

pub use ident::*;
pub use path::*;

#[cfg(verus_only)]
use crate::args::*;
use crate::lex::vec_of;
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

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
