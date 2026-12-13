//! The output context (spec 4.7, `Spec/Html.lean`): the output read as
//! HTML, one character at a time, by a simplified tokenizer, and where an
//! interpolation may go.
//!
//! `SHtml` and `html_step` port the Lean definitions; `Html` is the
//! executable state, read as `SHtml` by `view`, and `step` is proved to
//! compute `html_step`.

use crate::tag::ident::{eq_lit, is_alpha_exec};
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// The quote around an attribute value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Quote {
    Dq,
    Sq,
}

/// Where in a tag (`TagPos`). Attribute names are lowercased.
pub ghost enum SPos {
    Name,
    BeforeAttr,
    AttrName(Seq<char>),
    AfterAttrName(Seq<char>),
    BeforeValue(Seq<char>),
    /// In a quoted value: the attribute, the quote, and the value's start
    /// read as a URL (`url_push`).
    Quoted(Seq<char>, Quote, Seq<char>),
    Unquoted,
    AfterValue,
    SelfClosing,
}

/// The output context (`Html`).
pub ghost enum SHtml {
    Data,
    TagOpen,
    EndTagOpen,
    /// In a tag: the lowercased element name, whether it is an end tag, where.
    Tag(Seq<char>, bool, SPos),
    /// After `<!` (`true`: after `<!-`).
    Markup(bool),
    Bogus,
    /// In a comment; the stage of finding its end (`commentStep`).
    Comment(nat),
    /// In the text of a raw text element: its name, and how much of `</name` is read.
    Raw(Seq<char>, nat),
}

pub open spec fn is_html_ws(c: char) -> bool {
    c == '\t' || c == '\n' || c == '\x0C' || c == '\r' || c == ' '
}

pub open spec fn is_alpha(c: char) -> bool {
    ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')
}

pub open spec fn lower_ascii(c: char) -> char {
    if 'A' <= c && c <= 'Z' { ((c as u8) + 32) as u8 as char } else { c }
}

/// The elements whose contents are raw text (`rawTags`).
pub open spec fn is_raw_tag(name: Seq<char>) -> bool {
    name =~= seq!['s', 'c', 'r', 'i', 'p', 't']
        || name =~= seq!['s', 't', 'y', 'l', 'e']
        || name =~= seq!['t', 'e', 'x', 't', 'a', 'r', 'e', 'a']
        || name =~= seq!['t', 'i', 't', 'l', 'e']
        || name =~= seq!['x', 'm', 'p']
        || name =~= seq!['i', 'f', 'r', 'a', 'm', 'e']
        || name =~= seq!['n', 'o', 'e', 'm', 'b', 'e', 'd']
        || name =~= seq!['n', 'o', 'f', 'r', 'a', 'm', 'e', 's']
        || name =~= seq!['n', 'o', 's', 'c', 'r', 'i', 'p', 't']
}

/// `closeTag`.
pub open spec fn close_tag(name: Seq<char>, is_end: bool) -> SHtml {
    if !is_end && is_raw_tag(name) { SHtml::Raw(name, 0) } else { SHtml::Data }
}

/// `beforeAttrStep`.
pub open spec fn before_attr_step(name: Seq<char>, is_end: bool, c: char) -> SHtml {
    if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::BeforeAttr) }
    else if c == '/' { SHtml::Tag(name, is_end, SPos::SelfClosing) }
    else if c == '>' { close_tag(name, is_end) }
    else { SHtml::Tag(name, is_end, SPos::AttrName(seq![lower_ascii(c)])) }
}

/// `urlPush`: tab, LF and CR are dropped, so are leading controls and
/// spaces; letters are lowercased; at most 11 characters are kept.
pub open spec fn url_push(pre: Seq<char>, c: char) -> Seq<char> {
    if c == '\t' || c == '\n' || c == '\r' { pre }
    else if pre.len() == 0 && (c as u32) <= 0x20 { pre }
    else if pre.len() < 11 { pre.push(lower_ascii(c)) }
    else { pre }
}

/// `tagStep`.
pub open spec fn tag_step(name: Seq<char>, is_end: bool, pos: SPos, c: char) -> SHtml {
    match pos {
        SPos::Name =>
            if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::BeforeAttr) }
            else if c == '/' { SHtml::Tag(name, is_end, SPos::SelfClosing) }
            else if c == '>' { close_tag(name, is_end) }
            else { SHtml::Tag(name.push(lower_ascii(c)), is_end, SPos::Name) },
        SPos::BeforeAttr => before_attr_step(name, is_end, c),
        SPos::AttrName(n) =>
            if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::AfterAttrName(n)) }
            else if c == '/' { SHtml::Tag(name, is_end, SPos::SelfClosing) }
            else if c == '>' { close_tag(name, is_end) }
            else if c == '=' { SHtml::Tag(name, is_end, SPos::BeforeValue(n)) }
            else { SHtml::Tag(name, is_end, SPos::AttrName(n.push(lower_ascii(c)))) },
        SPos::AfterAttrName(n) =>
            if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::AfterAttrName(n)) }
            else if c == '/' { SHtml::Tag(name, is_end, SPos::SelfClosing) }
            else if c == '>' { close_tag(name, is_end) }
            else if c == '=' { SHtml::Tag(name, is_end, SPos::BeforeValue(n)) }
            else { SHtml::Tag(name, is_end, SPos::AttrName(seq![lower_ascii(c)])) },
        SPos::BeforeValue(n) =>
            if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::BeforeValue(n)) }
            else if c == '"' { SHtml::Tag(name, is_end, SPos::Quoted(n, Quote::Dq, Seq::empty())) }
            else if c == '\'' { SHtml::Tag(name, is_end, SPos::Quoted(n, Quote::Sq, Seq::empty())) }
            else if c == '>' { close_tag(name, is_end) }
            else { SHtml::Tag(name, is_end, SPos::Unquoted) },
        SPos::Quoted(n, q, pre) =>
            if c == (match q { Quote::Dq => '"', Quote::Sq => '\'' }) {
                SHtml::Tag(name, is_end, SPos::AfterValue)
            } else {
                SHtml::Tag(name, is_end, SPos::Quoted(n, q, url_push(pre, c)))
            },
        SPos::Unquoted =>
            if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::BeforeAttr) }
            else if c == '>' { close_tag(name, is_end) }
            else { SHtml::Tag(name, is_end, SPos::Unquoted) },
        SPos::AfterValue => before_attr_step(name, is_end, c),
        SPos::SelfClosing => before_attr_step(name, is_end, c),
    }
}

/// The `k`th character of `</name`.
pub open spec fn raw_pat(name: Seq<char>, k: nat) -> char {
    if k == 0 { '<' } else if k == 1 { '/' } else { name[k - 2] }
}

/// `rawStep`.
pub open spec fn raw_step(name: Seq<char>, k: nat, c: char) -> SHtml {
    let restart = if c == '<' { SHtml::Raw(name, 1) } else { SHtml::Raw(name, 0) };
    if k < name.len() + 2 {
        if lower_ascii(c) == raw_pat(name, k) { SHtml::Raw(name, k + 1) } else { restart }
    } else if is_html_ws(c) { SHtml::Tag(name, true, SPos::BeforeAttr) }
    else if c == '/' { SHtml::Tag(name, true, SPos::SelfClosing) }
    else if c == '>' { SHtml::Data }
    else { restart }
}

/// `commentStep`.
pub open spec fn comment_step(k: nat, c: char) -> SHtml {
    if k == 0 {
        if c == '-' { SHtml::Comment(1) } else if c == '>' { SHtml::Data } else { SHtml::Comment(2) }
    } else if k == 1 {
        if c == '-' { SHtml::Comment(4) } else if c == '>' { SHtml::Data } else { SHtml::Comment(2) }
    } else if k == 3 {
        if c == '-' { SHtml::Comment(4) } else { SHtml::Comment(2) }
    } else if k == 4 {
        if c == '>' { SHtml::Data } else if c == '!' { SHtml::Comment(5) }
        else if c == '-' { SHtml::Comment(4) } else { SHtml::Comment(2) }
    } else if k == 5 {
        if c == '-' { SHtml::Comment(3) } else if c == '>' { SHtml::Data } else { SHtml::Comment(2) }
    } else {
        if c == '-' { SHtml::Comment(3) } else { SHtml::Comment(2) }
    }
}

/// `htmlStep`: the context after one more character.
pub open spec fn html_step(st: SHtml, c: char) -> SHtml {
    match st {
        SHtml::Data => if c == '<' { SHtml::TagOpen } else { SHtml::Data },
        SHtml::TagOpen =>
            if is_alpha(c) { SHtml::Tag(seq![lower_ascii(c)], false, SPos::Name) }
            else if c == '/' { SHtml::EndTagOpen }
            else if c == '!' { SHtml::Markup(false) }
            else if c == '?' { SHtml::Bogus }
            else if c == '<' { SHtml::TagOpen }
            else { SHtml::Data },
        SHtml::EndTagOpen =>
            if is_alpha(c) { SHtml::Tag(seq![lower_ascii(c)], true, SPos::Name) }
            else if c == '>' { SHtml::Data }
            else { SHtml::Bogus },
        SHtml::Markup(dash) =>
            if c == '-' { if dash { SHtml::Comment(0) } else { SHtml::Markup(true) } }
            else if c == '>' { SHtml::Data }
            else { SHtml::Bogus },
        SHtml::Bogus => if c == '>' { SHtml::Data } else { SHtml::Bogus },
        SHtml::Comment(k) => comment_step(k, c),
        SHtml::Raw(name, k) => raw_step(name, k, c),
        SHtml::Tag(name, is_end, pos) => tag_step(name, is_end, pos, c),
    }
}

/// `htmlFeed`: the context after a string.
pub open spec fn html_feed(st: SHtml, s: Seq<char>) -> SHtml
    decreases s.len(),
{
    if s.len() == 0 { st } else { html_step(html_feed(st, s.drop_last()), s.last()) }
}

pub proof fn lemma_html_feed_append(st: SHtml, a: Seq<char>, b: Seq<char>)
    ensures html_feed(st, a + b) == html_feed(html_feed(st, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_html_feed_append(st, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// `t.foldl urlPush pre`.
pub open spec fn url_fold(pre: Seq<char>, t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 { pre } else { url_push(url_fold(pre, t.drop_last()), t.last()) }
}

/// `forbiddenAttr`: event handlers (`on...`), `srcdoc`, and SVG animation values.
pub open spec fn forbidden_attr(n: Seq<char>) -> bool {
    (n.len() >= 2 && n[0] == 'o' && n[1] == 'n')
        || n =~= seq!['s', 'r', 'c', 'd', 'o', 'c']
        || n =~= seq!['t', 'o']
        || n =~= seq!['f', 'r', 'o', 'm']
        || n =~= seq!['v', 'a', 'l', 'u', 'e', 's']
        || n =~= seq!['b', 'y']
}

/// The attributes whose value is a URL (`urlAttr`).
pub open spec fn url_attr(n: Seq<char>) -> bool {
    n =~= seq!['a', 'c', 't', 'i', 'o', 'n']
        || n =~= seq!['b', 'a', 'c', 'k', 'g', 'r', 'o', 'u', 'n', 'd']
        || n =~= seq!['c', 'i', 't', 'e']
        || n =~= seq!['c', 'l', 'a', 's', 's', 'i', 'd']
        || n =~= seq!['c', 'o', 'd', 'e', 'b', 'a', 's', 'e']
        || n =~= seq!['d', 'a', 't', 'a']
        || n =~= seq!['d', 'y', 'n', 's', 'r', 'c']
        || n =~= seq!['f', 'o', 'r', 'm', 'a', 'c', 't', 'i', 'o', 'n']
        || n =~= seq!['h', 'r', 'e', 'f']
        || n =~= seq!['i', 'c', 'o', 'n']
        || n =~= seq!['l', 'o', 'n', 'g', 'd', 'e', 's', 'c']
        || n =~= seq!['l', 'o', 'w', 's', 'r', 'c']
        || n =~= seq!['m', 'a', 'n', 'i', 'f', 'e', 's', 't']
        || n =~= seq!['p', 'o', 's', 't', 'e', 'r']
        || n =~= seq!['s', 'r', 'c']
        || n =~= seq!['x', 'l', 'i', 'n', 'k', ':', 'h', 'r', 'e', 'f']
}

/// `dangerousUrl`: starts with `javascript:`, `vbscript:` or `data:`.
pub open spec fn dangerous_url(pre: Seq<char>) -> bool {
    let js = seq!['j', 'a', 'v', 'a', 's', 'c', 'r', 'i', 'p', 't', ':'];
    let vb = seq!['v', 'b', 's', 'c', 'r', 'i', 'p', 't', ':'];
    let da = seq!['d', 'a', 't', 'a', ':'];
    (pre.len() >= 11 && pre.subrange(0, 11) =~= js)
        || (pre.len() >= 9 && pre.subrange(0, 9) =~= vb)
        || (pre.len() >= 5 && pre.subrange(0, 5) =~= da)
}

/// `varCtxOk`: an interpolation whose escaped text is `t` may be output in
/// the context `st`.
pub open spec fn var_ctx_ok(st: SHtml, t: Seq<char>) -> bool {
    match st {
        SHtml::Data | SHtml::Bogus | SHtml::Comment(_) | SHtml::Raw(_, _) => true,
        SHtml::Tag(_, _, SPos::Quoted(n, _, pre)) =>
            !forbidden_attr(n) && (!url_attr(n) || dangerous_url(pre) || !dangerous_url(url_fold(pre, t))),
        _ => false,
    }
}

// ---- The executable state ----

/// The kind of context (`Html`'s constructors).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Data,
    TagOpen,
    EndTagOpen,
    Tag,
    Markup,
    Bogus,
    Comment,
    Raw,
}

/// Where in a tag (`TagPos`'s constructors).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Place {
    Name,
    BeforeAttr,
    AttrName,
    AfterAttrName,
    BeforeValue,
    Quoted,
    Unquoted,
    AfterValue,
    SelfClosing,
}

/// The context, as the code holds it: the kind, and the fields that kind
/// reads (the others are left as they were, so that their buffers are used
/// again rather than allocated for every tag).
pub struct Html {
    pub mode: Mode,
    /// The element's name (`Tag`, `Raw`).
    pub name: Vec<char>,
    pub is_end: bool,
    pub place: Place,
    /// The attribute's name (`AttrName` to `Quoted`).
    pub attr: Vec<char>,
    pub quote: Quote,
    /// The value's start, read as a URL (`Quoted`).
    pub pre: Vec<char>,
    /// `Markup`: after `<!-`.
    pub dash: bool,
    /// `Comment`'s stage, or how much of `</name` is read (`Raw`).
    pub k: u8,
}

pub open spec fn place_view(h: Html) -> SPos {
    match h.place {
        Place::Name => SPos::Name,
        Place::BeforeAttr => SPos::BeforeAttr,
        Place::AttrName => SPos::AttrName(h.attr@),
        Place::AfterAttrName => SPos::AfterAttrName(h.attr@),
        Place::BeforeValue => SPos::BeforeValue(h.attr@),
        Place::Quoted => SPos::Quoted(h.attr@, h.quote, h.pre@),
        Place::Unquoted => SPos::Unquoted,
        Place::AfterValue => SPos::AfterValue,
        Place::SelfClosing => SPos::SelfClosing,
    }
}

/// The context the executable state stands for.
pub open spec fn hview(h: Html) -> SHtml {
    match h.mode {
        Mode::Data => SHtml::Data,
        Mode::TagOpen => SHtml::TagOpen,
        Mode::EndTagOpen => SHtml::EndTagOpen,
        Mode::Tag => SHtml::Tag(h.name@, h.is_end, place_view(h)),
        Mode::Markup => SHtml::Markup(h.dash),
        Mode::Bogus => SHtml::Bogus,
        Mode::Comment => SHtml::Comment(h.k as nat),
        Mode::Raw => SHtml::Raw(h.name@, h.k as nat),
    }
}

/// The counters stay small: a comment's stage is at most 5, and a raw text
/// element's name is one of `rawTags`.
pub open spec fn hwf(h: Html) -> bool {
    match h.mode {
        Mode::Comment => h.k <= 5,
        Mode::Raw => h.name@.len() <= 8 && h.k as nat <= h.name@.len() + 2,
        _ => true,
    }
}

impl Html {
    /// The data state, where a render starts.
    pub fn new() -> (r: Html)
        ensures hwf(r), hview(r) == SHtml::Data,
    {
        Html {
            mode: Mode::Data,
            name: Vec::new(),
            is_end: false,
            place: Place::Name,
            attr: Vec::new(),
            quote: Quote::Dq,
            pre: Vec::new(),
            dash: false,
            k: 0,
        }
    }
}

pub fn is_html_ws_exec(c: char) -> (r: bool)
    ensures r == is_html_ws(c),
{
    c == '\t' || c == '\n' || c == '\x0C' || c == '\r' || c == ' '
}

pub fn lower_exec(c: char) -> (r: char)
    ensures r == lower_ascii(c),
{
    if 'A' <= c && c <= 'Z' { ((c as u8) + 32) as char } else { c }
}

pub fn is_raw_tag_exec(w: &Vec<char>) -> (r: bool)
    ensures r == is_raw_tag(w@),
{
    let n = w.len();
    let r = eq_lit(w, 0, n, &['s', 'c', 'r', 'i', 'p', 't'])
        || eq_lit(w, 0, n, &['s', 't', 'y', 'l', 'e'])
        || eq_lit(w, 0, n, &['t', 'e', 'x', 't', 'a', 'r', 'e', 'a'])
        || eq_lit(w, 0, n, &['t', 'i', 't', 'l', 'e'])
        || eq_lit(w, 0, n, &['x', 'm', 'p'])
        || eq_lit(w, 0, n, &['i', 'f', 'r', 'a', 'm', 'e'])
        || eq_lit(w, 0, n, &['n', 'o', 'e', 'm', 'b', 'e', 'd'])
        || eq_lit(w, 0, n, &['n', 'o', 'f', 'r', 'a', 'm', 'e', 's'])
        || eq_lit(w, 0, n, &['n', 'o', 's', 'c', 'r', 'i', 'p', 't']);
    proof { assert(w@.subrange(0, n as int) =~= w@); }
    r
}

/// Make `v` the one character `c`, in its buffer.
fn set_single(v: &mut Vec<char>, c: char)
    ensures final(v)@ == seq![c],
{
    v.clear();
    v.push(c);
    proof { assert(final(v)@ =~= seq![c]); }
}

/// `closeTag`, for the tag in `h`.
fn close_tag_mut(h: &mut Html)
    requires old(h).mode == Mode::Tag,
    ensures hwf(*final(h)), hview(*final(h)) == close_tag(old(h).name@, old(h).is_end),
{
    if !h.is_end && is_raw_tag_exec(&h.name) {
        h.mode = Mode::Raw;
        h.k = 0;
    } else {
        h.mode = Mode::Data;
    }
}

/// `beforeAttrStep`, for the tag in `h`.
fn before_attr_mut(h: &mut Html, c: char)
    requires old(h).mode == Mode::Tag,
    ensures
        hwf(*final(h)),
        hview(*final(h)) == before_attr_step(old(h).name@, old(h).is_end, c),
{
    if is_html_ws_exec(c) {
        h.place = Place::BeforeAttr;
    } else if c == '/' {
        h.place = Place::SelfClosing;
    } else if c == '>' {
        close_tag_mut(h);
    } else {
        set_single(&mut h.attr, lower_exec(c));
        h.place = Place::AttrName;
    }
}

/// `urlPush`, in place.
pub fn url_push_mut(pre: &mut Vec<char>, c: char)
    ensures final(pre)@ == url_push(old(pre)@, c),
{
    if c == '\t' || c == '\n' || c == '\r' {
    } else if pre.len() == 0 && (c as u32) <= 0x20 {
    } else if pre.len() < 11 {
        pre.push(lower_exec(c));
    }
}

/// `tagStep`, for the tag in `h`.
fn tag_step_mut(h: &mut Html, c: char)
    requires old(h).mode == Mode::Tag,
    ensures
        hwf(*final(h)),
        hview(*final(h)) == tag_step(old(h).name@, old(h).is_end, place_view(*old(h)), c),
{
    match h.place {
        Place::Name => {
            if is_html_ws_exec(c) { h.place = Place::BeforeAttr; }
            else if c == '/' { h.place = Place::SelfClosing; }
            else if c == '>' { close_tag_mut(h); }
            else { h.name.push(lower_exec(c)); }
        }
        Place::BeforeAttr => before_attr_mut(h, c),
        Place::AttrName => {
            if is_html_ws_exec(c) { h.place = Place::AfterAttrName; }
            else if c == '/' { h.place = Place::SelfClosing; }
            else if c == '>' { close_tag_mut(h); }
            else if c == '=' { h.place = Place::BeforeValue; }
            else { h.attr.push(lower_exec(c)); }
        }
        Place::AfterAttrName => {
            if is_html_ws_exec(c) {}
            else if c == '/' { h.place = Place::SelfClosing; }
            else if c == '>' { close_tag_mut(h); }
            else if c == '=' { h.place = Place::BeforeValue; }
            else {
                set_single(&mut h.attr, lower_exec(c));
                h.place = Place::AttrName;
            }
        }
        Place::BeforeValue => {
            if is_html_ws_exec(c) {}
            else if c == '"' || c == '\'' {
                h.quote = if c == '"' { Quote::Dq } else { Quote::Sq };
                h.pre.clear();
                h.place = Place::Quoted;
            }
            else if c == '>' { close_tag_mut(h); }
            else { h.place = Place::Unquoted; }
        }
        Place::Quoted => {
            let qc = match h.quote { Quote::Dq => '"', Quote::Sq => '\'' };
            if c == qc {
                h.place = Place::AfterValue;
            } else {
                url_push_mut(&mut h.pre, c);
            }
        }
        Place::Unquoted => {
            if is_html_ws_exec(c) { h.place = Place::BeforeAttr; }
            else if c == '>' { close_tag_mut(h); }
        }
        Place::AfterValue => before_attr_mut(h, c),
        Place::SelfClosing => before_attr_mut(h, c),
    }
}

/// `rawStep`, for the raw text element in `h`.
fn raw_step_mut(h: &mut Html, c: char)
    requires old(h).mode == Mode::Raw, hwf(*old(h)),
    ensures hwf(*final(h)), hview(*final(h)) == raw_step(old(h).name@, old(h).k as nat, c),
{
    let n = h.name.len();
    let k = h.k;
    if (k as usize) < n + 2 {
        let pc = if k == 0 { '<' } else if k == 1 { '/' } else { h.name[(k - 2) as usize] };
        if lower_exec(c) == pc {
            h.k = k + 1;
        } else if c == '<' {
            h.k = 1;
        } else {
            h.k = 0;
        }
    } else if is_html_ws_exec(c) {
        h.mode = Mode::Tag;
        h.is_end = true;
        h.place = Place::BeforeAttr;
    } else if c == '/' {
        h.mode = Mode::Tag;
        h.is_end = true;
        h.place = Place::SelfClosing;
    } else if c == '>' {
        h.mode = Mode::Data;
    } else if c == '<' {
        h.k = 1;
    } else {
        h.k = 0;
    }
}

/// `commentStep`: the next stage, or `None` for the end of the comment.
fn comment_next(k: u8, c: char) -> (r: Option<u8>)
    ensures
        match r {
            Some(j) => j <= 5 && comment_step(k as nat, c) == SHtml::Comment(j as nat),
            None => comment_step(k as nat, c) == SHtml::Data,
        },
{
    if k == 0 {
        if c == '-' { Some(1) } else if c == '>' { None } else { Some(2) }
    } else if k == 1 {
        if c == '-' { Some(4) } else if c == '>' { None } else { Some(2) }
    } else if k == 3 {
        if c == '-' { Some(4) } else { Some(2) }
    } else if k == 4 {
        if c == '>' { None } else if c == '!' { Some(5) }
        else if c == '-' { Some(4) } else { Some(2) }
    } else if k == 5 {
        if c == '-' { Some(3) } else if c == '>' { None } else { Some(2) }
    } else {
        if c == '-' { Some(3) } else { Some(2) }
    }
}

/// `htmlStep`, in place.
pub fn step(h: &mut Html, c: char)
    requires hwf(*old(h)),
    ensures hwf(*final(h)), hview(*final(h)) == html_step(hview(*old(h)), c),
{
    match h.mode {
        Mode::Data => {
            if c == '<' { h.mode = Mode::TagOpen; }
        }
        Mode::TagOpen => {
            if is_alpha_exec(c) {
                set_single(&mut h.name, lower_exec(c));
                h.mode = Mode::Tag;
                h.is_end = false;
                h.place = Place::Name;
            }
            else if c == '/' { h.mode = Mode::EndTagOpen; }
            else if c == '!' { h.mode = Mode::Markup; h.dash = false; }
            else if c == '?' { h.mode = Mode::Bogus; }
            else if c == '<' {}
            else { h.mode = Mode::Data; }
        }
        Mode::EndTagOpen => {
            if is_alpha_exec(c) {
                set_single(&mut h.name, lower_exec(c));
                h.mode = Mode::Tag;
                h.is_end = true;
                h.place = Place::Name;
            }
            else if c == '>' { h.mode = Mode::Data; }
            else { h.mode = Mode::Bogus; }
        }
        Mode::Markup => {
            if c == '-' {
                if h.dash { h.mode = Mode::Comment; h.k = 0; } else { h.dash = true; }
            }
            else if c == '>' { h.mode = Mode::Data; }
            else { h.mode = Mode::Bogus; }
        }
        Mode::Bogus => {
            if c == '>' { h.mode = Mode::Data; }
        }
        Mode::Comment => {
            match comment_next(h.k, c) {
                Some(j) => { h.k = j; }
                None => { h.mode = Mode::Data; }
            }
        }
        Mode::Raw => raw_step_mut(h, c),
        Mode::Tag => tag_step_mut(h, c),
    }
}

pub proof fn lemma_html_feed_push(st: SHtml, s: Seq<char>, c: char)
    ensures html_feed(st, s.push(c)) == html_step(html_feed(st, s), c),
{
    assert(s.push(c).drop_last() =~= s);
}

/// The text before the first `stop`, an ASCII character, and the rest from it.
///
/// **Trusted.** The body looks for the byte `stop` and splits there. In UTF-8
/// an ASCII byte is that character and is never part of another one, so the
/// split is at a character boundary, and no character before it is `stop`.
#[verifier::external_body]
pub fn split_before<'s>(s: &'s str, stop: u8) -> (r: (&'s str, &'s str))
    requires stop < 128,
    ensures
        r.0@ + r.1@ == s@,
        forall|i: int| 0 <= i < r.0@.len() ==> r.0@[i] != (stop as char),
{
    match s.as_bytes().iter().position(|&b| b == stop) {
        Some(i) => s.split_at(i),
        None => (s, ""),
    }
}

/// The first character, and the rest.
///
/// **Trusted.** The body is the standard library's `chars().next()` and
/// `as_str()` (what is left after it).
#[verifier::external_body]
pub fn split_first<'s>(s: &'s str) -> (r: Option<(char, &'s str)>)
    ensures
        match r {
            None => s@.len() == 0,
            Some((c, rest)) => s@ == seq![c] + rest@,
        },
{
    let mut it = s.chars();
    match it.next() {
        Some(c) => Some((c, it.as_str())),
        None => None,
    }
}

/// In the context `st`, every character but `stop` leaves it as it is.
pub open spec fn quiet(st: SHtml, stop: char) -> bool {
    forall|c: char| c != stop ==> #[trigger] html_step(st, c) == st
}

/// A string without `stop` leaves a context where only `stop` matters as it is.
pub proof fn lemma_feed_quiet(st: SHtml, stop: char, t: Seq<char>)
    requires quiet(st, stop), forall|i: int| 0 <= i < t.len() ==> t[i] != stop,
    ensures html_feed(st, t) == st,
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_feed_quiet(st, stop, t.drop_last());
        assert(t.last() != stop);
    }
}

/// The one character that can change the context, where there is one: then
/// the text up to it can be passed over without reading it.
fn quiet_stop(h: &Html) -> (r: Option<u8>)
    requires hwf(*h),
    ensures r is Some ==> r->Some_0 < 128 && quiet(hview(*h), r->Some_0 as char),
{
    match h.mode {
        Mode::Data => Some(b'<'),
        Mode::Bogus => Some(b'>'),
        Mode::Comment => if h.k == 2 { Some(b'-') } else { None },
        Mode::Raw => {
            if h.k == 0 {
                proof {
                    assert forall|c: char| c != '<' implies #[trigger] html_step(hview(*h), c) == hview(*h) by {
                        assert(lower_ascii(c) != '<');
                    }
                }
                Some(b'<')
            } else {
                None
            }
        }
        Mode::Tag => match h.place {
            Place::Quoted => {
                if h.pre.len() >= 11 {
                    match h.quote {
                        Quote::Dq => Some(b'"'),
                        Quote::Sq => Some(b'\''),
                    }
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// `htmlFeed`: the context after `s`.
pub fn feed(h: &mut Html, s: &str)
    requires hwf(*old(h)),
    ensures hwf(*final(h)), hview(*final(h)) == html_feed(hview(*old(h)), s@),
{
    let ghost st = hview(*h);
    let ghost mut read: Seq<char> = Seq::empty();
    let mut rest = s;
    loop
        invariant
            st == hview(*old(h)),
            read + rest@ == s@,
            hwf(*h),
            hview(*h) == html_feed(st, read),
        decreases rest@.len(),
    {
        if let Some(stop) = quiet_stop(h) {
            let (_quiet_part, after) = split_before(rest, stop);
            proof {
                lemma_feed_quiet(hview(*h), stop as char, _quiet_part@);
                lemma_html_feed_append(st, read, _quiet_part@);
                assert(read + _quiet_part@ + after@ =~= read + rest@);
                read = read + _quiet_part@;
            }
            rest = after;
        }
        match split_first(rest) {
            None => {
                proof { assert(read + rest@ =~= read); }
                return;
            }
            Some((c, after)) => {
                step(h, c);
                proof {
                    lemma_html_feed_push(st, read, c);
                    assert(read.push(c) + after@ =~= read + rest@);
                    read = read.push(c);
                }
                rest = after;
            }
        }
    }
}

/// Without `<`, the data state stays.
pub proof fn lemma_feed_data(t: Seq<char>)
    requires forall|i: int| 0 <= i < t.len() ==> t[i] != '<',
    ensures html_feed(SHtml::Data, t) == SHtml::Data,
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_feed_data(t.drop_last());
    }
}

pub fn forbidden_attr_exec(n: &Vec<char>) -> (r: bool)
    ensures r == forbidden_attr(n@),
{
    let len = n.len();
    let r = (len >= 2 && n[0] == 'o' && n[1] == 'n')
        || eq_lit(n, 0, len, &['s', 'r', 'c', 'd', 'o', 'c'])
        || eq_lit(n, 0, len, &['t', 'o'])
        || eq_lit(n, 0, len, &['f', 'r', 'o', 'm'])
        || eq_lit(n, 0, len, &['v', 'a', 'l', 'u', 'e', 's'])
        || eq_lit(n, 0, len, &['b', 'y']);
    proof { assert(n@.subrange(0, len as int) =~= n@); }
    r
}

pub fn url_attr_exec(n: &Vec<char>) -> (r: bool)
    ensures r == url_attr(n@),
{
    let len = n.len();
    let r = eq_lit(n, 0, len, &['a', 'c', 't', 'i', 'o', 'n'])
        || eq_lit(n, 0, len, &['b', 'a', 'c', 'k', 'g', 'r', 'o', 'u', 'n', 'd'])
        || eq_lit(n, 0, len, &['c', 'i', 't', 'e'])
        || eq_lit(n, 0, len, &['c', 'l', 'a', 's', 's', 'i', 'd'])
        || eq_lit(n, 0, len, &['c', 'o', 'd', 'e', 'b', 'a', 's', 'e'])
        || eq_lit(n, 0, len, &['d', 'a', 't', 'a'])
        || eq_lit(n, 0, len, &['d', 'y', 'n', 's', 'r', 'c'])
        || eq_lit(n, 0, len, &['f', 'o', 'r', 'm', 'a', 'c', 't', 'i', 'o', 'n'])
        || eq_lit(n, 0, len, &['h', 'r', 'e', 'f'])
        || eq_lit(n, 0, len, &['i', 'c', 'o', 'n'])
        || eq_lit(n, 0, len, &['l', 'o', 'n', 'g', 'd', 'e', 's', 'c'])
        || eq_lit(n, 0, len, &['l', 'o', 'w', 's', 'r', 'c'])
        || eq_lit(n, 0, len, &['m', 'a', 'n', 'i', 'f', 'e', 's', 't'])
        || eq_lit(n, 0, len, &['p', 'o', 's', 't', 'e', 'r'])
        || eq_lit(n, 0, len, &['s', 'r', 'c'])
        || eq_lit(n, 0, len, &['x', 'l', 'i', 'n', 'k', ':', 'h', 'r', 'e', 'f']);
    proof { assert(n@.subrange(0, len as int) =~= n@); }
    r
}

pub fn dangerous_url_exec(pre: &Vec<char>) -> (r: bool)
    ensures r == dangerous_url(pre@),
{
    let len = pre.len();
    (len >= 11 && eq_lit(pre, 0, 11, &['j', 'a', 'v', 'a', 's', 'c', 'r', 'i', 'p', 't', ':']))
        || (len >= 9 && eq_lit(pre, 0, 9, &['v', 'b', 's', 'c', 'r', 'i', 'p', 't', ':']))
        || (len >= 5 && eq_lit(pre, 0, 5, &['d', 'a', 't', 'a', ':']))
}

/// `t.foldl urlPush pre`.
pub fn url_fold_exec(pre: &Vec<char>, t: &str) -> (r: Vec<char>)
    ensures r@ == url_fold(pre@, t@),
{
    let mut f: Vec<char> = Vec::new();
    let mut k = 0;
    while k < pre.len()
        invariant 0 <= k <= pre@.len(), f@ == pre@.subrange(0, k as int),
        decreases pre@.len() - k,
    {
        f.push(pre[k]);
        proof { assert(f@ =~= pre@.subrange(0, k as int + 1)); }
        k += 1;
    }
    proof { assert(f@ =~= pre@); }
    let mut it = t.chars();
    let ghost mut idx: int = 0;
    let mut done = false;
    while !done
        invariant
            0 <= idx <= t@.len(),
            vstd::std_specs::iter::IteratorSpec::remaining(&it) == t@.subrange(idx, t@.len() as int),
            f@ == url_fold(pre@, t@.subrange(0, idx)),
            done ==> vstd::std_specs::iter::IteratorSpec::remaining(&it).len() == 0,
        decreases (t@.len() as int - idx) + (if done { 0int } else { 1int }),
    {
        if let Some(c) = it.next() {
            url_push_mut(&mut f, c);
            proof {
                assert(c == t@[idx]);
                let p = t@.subrange(0, idx);
                assert(t@.subrange(0, idx + 1) =~= p.push(c));
                assert(p.push(c).drop_last() =~= p);
                idx = idx + 1;
            }
        } else {
            done = true;
        }
    }
    proof { assert(t@.subrange(0, idx) =~= t@); }
    f
}

/// `varCtxOk`.
pub fn var_ok_exec(h: &Html, t: &str) -> (r: bool)
    ensures r == var_ctx_ok(hview(*h), t@),
{
    match h.mode {
        Mode::Data | Mode::Bogus | Mode::Comment | Mode::Raw => true,
        Mode::Tag => {
            if !matches!(h.place, Place::Quoted) {
                false
            } else if forbidden_attr_exec(&h.attr) {
                false
            } else if !url_attr_exec(&h.attr) || dangerous_url_exec(&h.pre) {
                true
            } else {
                let f = url_fold_exec(&h.pre, t);
                !dangerous_url_exec(&f)
            }
        }
        _ => false,
    }
}

} // verus!
