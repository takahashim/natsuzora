//! The output context (spec 4.7, `Spec/Html.lean`): the template's text
//! read as HTML by a simplified tokenizer, before anything is evaluated, to
//! find where each interpolation stands and whether it may stand there.
//!
//! The specification functions port the Lean definitions one for one. The
//! executable analyzer (`analyze_list`) is proved to compute
//! `analyze_nodes`, and gives, for each interpolation, the check its value
//! takes when it is evaluated (`Ann`, `check_of`): so a render does not read
//! the template's text as HTML again.

use crate::tag::ident::{eq_lit, is_alpha_exec};
#[cfg(verus_only)]
use crate::tag::ident::{is_alpha, is_id_char};
use crate::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

// ---------------------------------------------------------------- spec

/// The quote around an attribute value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Quote {
    Dq,
    Sq,
}

/// How an attribute is classified (`AttrKind`, spec 4.7.7).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AttrKind {
    Forbidden,
    Css,
    Url,
    Plain,
}

/// Where in a URL value (`UrlPos`, spec 4.7.4).
pub ghost enum SUrl {
    /// At the value's start; the template text so far, lowercased.
    Head(Seq<char>),
    /// At the value's start, after an interpolation.
    AfterData,
    /// The scheme is decided.
    Done,
}

/// Where in a tag (`TagPos`). Attribute names are lowercased.
pub ghost enum SPos {
    Name,
    /// Between attributes.
    Between,
    AttrName(Seq<char>),
    AfterAttrName(Seq<char>),
    BeforeValue(Seq<char>),
    /// In a quoted value: the attribute, the quote, its kind, where in a URL.
    Quoted(Seq<char>, Quote, AttrKind, SUrl),
    Unquoted,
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
    /// In a raw text element: its name, and how much of `</name` is read.
    Raw(Seq<char>, nat),
    Plaintext,
}

/// The policy (`Policy`, spec 4.7.7). Names are compared lowercased.
pub ghost struct SPolicy {
    /// The names and prefixes the user forbids, in addition (`Policy`).
    pub extra_attrs: Seq<Seq<char>>,
    pub extra_prefixes: Seq<Seq<char>>,
    /// The `data-` attributes the user does not want read as script attributes.
    pub allow_data: Seq<Seq<char>>,
    pub forbidden_attrs: Seq<Seq<char>>,
    pub forbidden_prefixes: Seq<Seq<char>>,
    pub forbidden_elem_attrs: Seq<(Seq<char>, Seq<char>)>,
    pub css_attrs: Seq<Seq<char>>,
    pub url_attrs: Seq<Seq<char>>,
    pub url_parts: Seq<Seq<char>>,
    pub schemes: Seq<Seq<char>>,
}

pub open spec fn is_html_ws(c: char) -> bool {
    c == '\t' || c == '\n' || c == '\x0C' || c == '\r' || c == ' '
}

pub open spec fn lower_ascii(c: char) -> char {
    if 'A' <= c && c <= 'Z' { ((c as u8) + 32) as u8 as char } else { c }
}

/// `lowerName`.
pub open spec fn lower_name(n: Seq<char>) -> Seq<char> {
    Seq::new(n.len(), |i: int| lower_ascii(n[i]))
}

/// `p.isPrefixOf s`.
pub open spec fn is_prefix(p: Seq<char>, s: Seq<char>) -> bool {
    p.len() <= s.len() && s.subrange(0, p.len() as int) =~= p
}

/// `hasInfix p (s.drop i)`.
pub open spec fn has_infix_from(p: Seq<char>, s: Seq<char>, i: int) -> bool
    decreases s.len() - i,
{
    if i < 0 || i >= s.len() {
        p.len() == 0
    } else {
        is_prefix(p, s.subrange(i, s.len() as int)) || has_infix_from(p, s, i + 1)
    }
}

/// `hasInfix`.
pub open spec fn has_infix(p: Seq<char>, s: Seq<char>) -> bool {
    has_infix_from(p, s, 0)
}

/// The first `:` at or after `i`, or -1.
pub open spec fn colon_from(n: Seq<char>, i: int) -> int
    decreases n.len() - i,
{
    if i < 0 || i >= n.len() {
        -1
    } else if n[i] == ':' {
        i
    } else {
        colon_from(n, i + 1)
    }
}

pub open spec fn data_dash() -> Seq<char> {
    seq!['d', 'a', 't', 'a', '-']
}

/// `compareName`: without `data-`, or after the first `:`.
pub open spec fn compare_name(n: Seq<char>) -> Seq<char> {
    if is_prefix(data_dash(), n) {
        n.subrange(5, n.len() as int)
    } else if colon_from(n, 0) >= 0 {
        n.subrange(colon_from(n, 0) + 1, n.len() as int)
    } else {
        n
    }
}

/// `inNames`, from the `i`th name.
pub open spec fn in_names(l: Seq<Seq<char>>, x: Seq<char>, i: int) -> bool
    decreases l.len() - i,
{
    if i < 0 || i >= l.len() {
        false
    } else {
        lower_name(l[i]) == x || in_names(l, x, i + 1)
    }
}

/// A forbidden prefix of `n` or of `m`, from the `i`th.
pub open spec fn prefix_any(l: Seq<Seq<char>>, n: Seq<char>, m: Seq<char>, i: int) -> bool
    decreases l.len() - i,
{
    if i < 0 || i >= l.len() {
        false
    } else {
        is_prefix(lower_name(l[i]), n) || is_prefix(lower_name(l[i]), m) || prefix_any(l, n, m, i + 1)
    }
}

/// A forbidden attribute of the element `e`, from the `i`th.
pub open spec fn elem_any(l: Seq<(Seq<char>, Seq<char>)>, e: Seq<char>, n: Seq<char>, m: Seq<char>, i: int) -> bool
    decreases l.len() - i,
{
    if i < 0 || i >= l.len() {
        false
    } else {
        (lower_name(l[i].0) == e && (lower_name(l[i].1) == n || lower_name(l[i].1) == m))
            || elem_any(l, e, n, m, i + 1)
    }
}

/// A part of a URL attribute's name in `m`, from the `i`th.
pub open spec fn part_any(l: Seq<Seq<char>>, m: Seq<char>, i: int) -> bool
    decreases l.len() - i,
{
    if i < 0 || i >= l.len() {
        false
    } else {
        has_infix(lower_name(l[i]), m) || part_any(l, m, i + 1)
    }
}

pub open spec fn xmlns_colon() -> Seq<char> {
    seq!['x', 'm', 'l', 'n', 's', ':']
}

/// `attrKind`: `e` is the element's name, `n` the attribute's (lowercased). A `data-` attribute the
/// user allows (`data_allowed`) skips the script rule and takes the remaining ones.
pub open spec fn attr_kind(p: SPolicy, e: Seq<char>, n: Seq<char>) -> AttrKind {
    let m = compare_name(n);
    let is_css = in_names(p.css_attrs, n, 0) || in_names(p.css_attrs, m, 0);
    let is_url = in_names(p.url_attrs, n, 0) || in_names(p.url_attrs, m, 0) || part_any(p.url_parts, m, 0)
        || is_prefix(xmlns_colon(), n);
    if (elem_any(p.forbidden_elem_attrs, e, n, m, 0) || in_names(p.forbidden_attrs, n, 0)
        || in_names(p.forbidden_attrs, m, 0) || prefix_any(p.forbidden_prefixes, n, m, 0)) && !data_allowed(p, n) {
        AttrKind::Forbidden
    } else if is_url {
        AttrKind::Url
    } else if is_css {
        AttrKind::Css
    } else {
        AttrKind::Plain
    }
}

/// `kindTracks`: the kinds whose value place is followed.
pub open spec fn kind_tracks(k: AttrKind) -> bool {
    k == AttrKind::Url
}

/// The elements whose contents are raw text (`rawTags`). Not `noscript`: its
/// contents are ordinary HTML where scripting is off, which is also how
/// `DOMParser` reads them (spec.md 4.7.7, design notes).
pub open spec fn is_raw_tag(name: Seq<char>) -> bool {
    name =~= seq!['s', 'c', 'r', 'i', 'p', 't']
        || name =~= seq!['s', 't', 'y', 'l', 'e']
        || name =~= seq!['t', 'e', 'x', 't', 'a', 'r', 'e', 'a']
        || name =~= seq!['t', 'i', 't', 'l', 'e']
        || name =~= seq!['x', 'm', 'p']
        || name =~= seq!['i', 'f', 'r', 'a', 'm', 'e']
        || name =~= seq!['n', 'o', 'e', 'm', 'b', 'e', 'd']
        || name =~= seq!['n', 'o', 'f', 'r', 'a', 'm', 'e', 's']
}

pub open spec fn is_plaintext(name: Seq<char>) -> bool {
    name =~= seq!['p', 'l', 'a', 'i', 'n', 't', 'e', 'x', 't']
}

/// `closeTag`.
pub open spec fn close_tag(name: Seq<char>, is_end: bool) -> SHtml {
    if is_end {
        SHtml::Data
    } else if is_plaintext(name) {
        SHtml::Plaintext
    } else if is_raw_tag(name) {
        SHtml::Raw(name, 0)
    } else {
        SHtml::Data
    }
}

/// `betweenStep`.
pub open spec fn between_step(name: Seq<char>, is_end: bool, c: char) -> SHtml {
    if is_html_ws(c) || c == '/' {
        SHtml::Tag(name, is_end, SPos::Between)
    } else if c == '>' {
        close_tag(name, is_end)
    } else {
        SHtml::Tag(name, is_end, SPos::AttrName(seq![lower_ascii(c)]))
    }
}

pub open spec fn is_url_term(c: char) -> bool {
    c == '/' || c == '\\' || c == '?' || c == '#'
}

pub open spec fn is_tab_or_newline(c: char) -> bool {
    c == '\t' || c == '\n' || c == '\r'
}

/// `urlStep`: `None` is a context error.
pub open spec fn url_step(u: SUrl, c: char) -> Option<SUrl> {
    if is_tab_or_newline(c) {
        Some(u)
    } else {
        match u {
            SUrl::Head(p) => if p.len() == 0 && (c as u32) <= 0x20 {
                Some(SUrl::Head(p))
            } else if is_url_term(c) || c == ':' {
                Some(SUrl::Done)
            } else if c == '&' {
                None
            } else {
                Some(SUrl::Head(p.push(lower_ascii(c))))
            },
            SUrl::AfterData => if is_url_term(c) {
                Some(SUrl::Done)
            } else if c == ':' || c == '&' {
                None
            } else {
                Some(SUrl::AfterData)
            },
            SUrl::Done => Some(SUrl::Done),
        }
    }
}

pub open spec fn quote_char(q: Quote) -> char {
    match q {
        Quote::Dq => '"',
        Quote::Sq => '\'',
    }
}

/// `tagStep`.
pub open spec fn tag_step(p: SPolicy, name: Seq<char>, is_end: bool, pos: SPos, c: char) -> Option<SHtml> {
    match pos {
        SPos::Name => Some(
            if is_html_ws(c) || c == '/' { SHtml::Tag(name, is_end, SPos::Between) }
            else if c == '>' { close_tag(name, is_end) }
            else { SHtml::Tag(name.push(lower_ascii(c)), is_end, SPos::Name) }),
        SPos::Between => Some(between_step(name, is_end, c)),
        SPos::AttrName(n) => Some(
            if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::AfterAttrName(n)) }
            else if c == '/' { SHtml::Tag(name, is_end, SPos::Between) }
            else if c == '>' { close_tag(name, is_end) }
            else if c == '=' { SHtml::Tag(name, is_end, SPos::BeforeValue(n)) }
            else { SHtml::Tag(name, is_end, SPos::AttrName(n.push(lower_ascii(c)))) }),
        SPos::AfterAttrName(n) => Some(
            if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::AfterAttrName(n)) }
            else if c == '/' { SHtml::Tag(name, is_end, SPos::Between) }
            else if c == '>' { close_tag(name, is_end) }
            else if c == '=' { SHtml::Tag(name, is_end, SPos::BeforeValue(n)) }
            else { SHtml::Tag(name, is_end, SPos::AttrName(seq![lower_ascii(c)])) }),
        SPos::BeforeValue(n) => Some(
            if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::BeforeValue(n)) }
            else if c == '"' {
                SHtml::Tag(name, is_end, SPos::Quoted(n, Quote::Dq, attr_kind(p, name, n), SUrl::Head(Seq::empty())))
            }
            else if c == '\'' {
                SHtml::Tag(name, is_end, SPos::Quoted(n, Quote::Sq, attr_kind(p, name, n), SUrl::Head(Seq::empty())))
            }
            else if c == '>' { close_tag(name, is_end) }
            else { SHtml::Tag(name, is_end, SPos::Unquoted) }),
        SPos::Quoted(n, q, k, u) =>
            if c == quote_char(q) {
                Some(SHtml::Tag(name, is_end, SPos::Between))
            } else if kind_tracks(k) {
                match url_step(u, c) {
                    Some(u2) => Some(SHtml::Tag(name, is_end, SPos::Quoted(n, q, k, u2))),
                    None => None,
                }
            } else {
                Some(SHtml::Tag(name, is_end, SPos::Quoted(n, q, k, u)))
            },
        SPos::Unquoted => Some(
            if is_html_ws(c) { SHtml::Tag(name, is_end, SPos::Between) }
            else if c == '>' { close_tag(name, is_end) }
            else { SHtml::Tag(name, is_end, SPos::Unquoted) }),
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
    } else if is_html_ws(c) || c == '/' {
        SHtml::Tag(name, true, SPos::Between)
    } else if c == '>' {
        SHtml::Data
    } else {
        restart
    }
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

/// `htmlStep`: the context after one more character of the template's text;
/// `None` is a context error.
pub open spec fn html_step(p: SPolicy, st: SHtml, c: char) -> Option<SHtml> {
    match st {
        SHtml::Data => Some(if c == '<' { SHtml::TagOpen } else { SHtml::Data }),
        SHtml::TagOpen => Some(
            if is_alpha(c) { SHtml::Tag(seq![lower_ascii(c)], false, SPos::Name) }
            else if c == '/' { SHtml::EndTagOpen }
            else if c == '!' { SHtml::Markup(false) }
            else if c == '?' { SHtml::Bogus }
            else if c == '<' { SHtml::TagOpen }
            else { SHtml::Data }),
        SHtml::EndTagOpen => Some(
            if is_alpha(c) { SHtml::Tag(seq![lower_ascii(c)], true, SPos::Name) }
            else if c == '>' { SHtml::Data }
            else { SHtml::Bogus }),
        SHtml::Markup(dash) => Some(
            if c == '-' { if dash { SHtml::Comment(0) } else { SHtml::Markup(true) } }
            else if c == '>' { SHtml::Data }
            else { SHtml::Bogus }),
        SHtml::Bogus => Some(if c == '>' { SHtml::Data } else { SHtml::Bogus }),
        SHtml::Comment(k) => Some(comment_step(k, c)),
        SHtml::Raw(name, k) => Some(raw_step(name, k, c)),
        SHtml::Plaintext => Some(SHtml::Plaintext),
        SHtml::Tag(name, is_end, pos) => tag_step(p, name, is_end, pos, c),
    }
}

/// `htmlFeed`: the context after a text.
pub open spec fn html_feed(p: SPolicy, st: SHtml, s: Seq<char>) -> Option<SHtml>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(st)
    } else {
        match html_feed(p, st, s.drop_last()) {
            Some(h) => html_step(p, h, s.last()),
            None => None,
        }
    }
}

pub proof fn lemma_html_feed_push(p: SPolicy, st: SHtml, s: Seq<char>, c: char)
    ensures
        html_feed(p, st, s.push(c)) == match html_feed(p, st, s) {
            Some(h) => html_step(p, h, c),
            None => None,
        },
{
    assert(s.push(c).drop_last() =~= s);
}

pub proof fn lemma_html_feed_append(p: SPolicy, st: SHtml, a: Seq<char>, b: Seq<char>)
    ensures
        html_feed(p, st, a + b) == match html_feed(p, st, a) {
            Some(h) => html_feed(p, h, b),
            None => None,
        },
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_html_feed_append(p, st, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// `varPos`: where escaped data leaves the state as it is: text, and a quoted
/// attribute value of any kind.
pub open spec fn var_pos(st: SHtml) -> bool {
    match st {
        SHtml::Data | SHtml::Bogus | SHtml::Plaintext => true,
        SHtml::Raw(name, k) => k == 0 && !(name =~= seq!['s', 'c', 'r', 'i', 'p', 't']) && !(name =~= seq!['s', 't', 'y', 'l', 'e']),
        SHtml::Tag(_, _, SPos::Quoted(_, _, _, _)) => true,
        _ => false,
    }
}

/// `dataAllowed`: a `data-` attribute the user does not want read as a script attribute.
pub open spec fn data_allowed(p: SPolicy, n: Seq<char>) -> bool {
    is_prefix(data_dash(), n) && in_names(p.allow_data, n, 0)
}

/// `jsBlocked`: in the value of a script attribute. A `data-` attribute the user allows is not one
/// (`attr_kind`).
pub open spec fn js_blocked(st: SHtml) -> bool {
    match st {
        SHtml::Tag(_, _, SPos::Quoted(_, _, AttrKind::Forbidden, _)) => true,
        _ => false,
    }
}

/// `extraForbidden`: in the value of an attribute the user forbids.
pub open spec fn extra_forbidden(p: SPolicy, st: SHtml) -> bool {
    match st {
        SHtml::Tag(_, _, SPos::Quoted(n, _, _, _)) =>
            in_names(p.extra_attrs, n, 0) || in_names(p.extra_attrs, compare_name(n), 0)
                || prefix_any(p.extra_prefixes, n, compare_name(n), 0),
        _ => false,
    }
}

/// `varAllowed`.
pub open spec fn var_allowed(p: SPolicy, st: SHtml) -> bool {
    var_pos(st) && !js_blocked(st) && !extra_forbidden(p, st)
}

/// `varNext`: after an interpolation at a URL value's start, the value has data.
pub open spec fn var_next(st: SHtml) -> SHtml {
    match st {
        SHtml::Tag(e, i, SPos::Quoted(n, q, AttrKind::Url, SUrl::Head(_))) =>
            SHtml::Tag(e, i, SPos::Quoted(n, q, AttrKind::Url, SUrl::AfterData)),
        _ => st,
    }
}

pub open spec fn javascript() -> Seq<char> {
    seq!['j', 'a', 'v', 'a', 's', 'c', 'r', 'i', 'p', 't']
}

pub open spec fn vbscript() -> Seq<char> {
    seq!['v', 'b', 's', 'c', 'r', 'i', 'p', 't']
}

/// `schemeOk`: `javascript` and `vbscript` are never allowed.
pub open spec fn scheme_ok(p: SPolicy, sch: Seq<char>) -> bool {
    sch != javascript() && sch != vbscript() && in_names(p.schemes, sch, 0)
}

pub open spec fn is_url_stop(c: char) -> bool {
    c == ':' || is_url_term(c)
}

/// The text without tabs, LFs and CRs.
pub open spec fn strip_tnl(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else if is_tab_or_newline(s.last()) {
        strip_tnl(s.drop_last())
    } else {
        strip_tnl(s.drop_last()).push(s.last())
    }
}

/// The first character after `i` that is not a control or a space, or the length.
pub open spec fn lead_from(v: Seq<char>, i: int) -> int
    decreases v.len() - i,
{
    if i < 0 || i >= v.len() {
        v.len() as int
    } else if (v[i] as u32) <= 0x20 {
        lead_from(v, i + 1)
    } else {
        i
    }
}

/// The first URL stop at or after `i`, or -1.
pub open spec fn stop_from(t: Seq<char>, i: int) -> int
    decreases t.len() - i,
{
    if i < 0 || i >= t.len() {
        -1
    } else if is_url_stop(t[i]) {
        i
    } else {
        stop_from(t, i + 1)
    }
}

/// The text `urlOk` looks for the scheme in.
pub open spec fn url_text(pre: Option<Seq<char>>, s: Seq<char>) -> Seq<char> {
    let v = lower_name(strip_tnl(s));
    match pre {
        Some(q) => if q.len() == 0 { v.subrange(lead_from(v, 0), v.len() as int) } else { q + v },
        None => v,
    }
}

/// `urlOk`: the check of an interpolation at a URL value's start, on its
/// string (before it is escaped). `pre`: the template text before it, or
/// `None` after an interpolation.
pub open spec fn url_ok(p: SPolicy, pre: Option<Seq<char>>, s: Seq<char>) -> bool {
    let t = url_text(pre, s);
    let k = stop_from(t, 0);
    if k >= 0 && t[k] == ':' {
        match pre {
            Some(_) => scheme_ok(p, t.subrange(0, k)),
            None => false,
        }
    } else {
        true
    }
}

/// `cssChar`: the characters data may have in a `style` value.
pub open spec fn css_char(c: char) -> bool {
    ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || ('0' <= c && c <= '9') || c == ' ' || c == '#' || c == '%'
        || c == '.' || c == ',' || c == '-' || c == '_'
}

pub open spec fn css_bad(c: char) -> bool {
    !css_char(c)
}

pub open spec fn any_css_bad(s: Seq<char>) -> bool {
    exists|i: int| 0 <= i < s.len() && css_bad(#[trigger] s[i])
}

/// `cssOk`: the check of an interpolation in a `style` value.
pub open spec fn css_ok(s: Seq<char>) -> bool {
    !any_css_bad(s)
}

/// `varOk`: the check of an interpolation's string at evaluation.
pub open spec fn var_ok(p: SPolicy, st: SHtml, s: Seq<char>) -> bool {
    match st {
        SHtml::Tag(_, _, SPos::Quoted(_, _, AttrKind::Url, SUrl::Head(q))) => url_ok(p, Some(q), s),
        SHtml::Tag(_, _, SPos::Quoted(_, _, AttrKind::Url, SUrl::AfterData)) => url_ok(p, None, s),
        SHtml::Tag(_, _, SPos::Quoted(_, _, AttrKind::Css, _)) => css_ok(s),
        _ => true,
    }
}

/// `joinHtml`.
pub open spec fn join_html(a: SHtml, b: SHtml) -> Option<SHtml> {
    if a == b {
        Some(a)
    } else {
        match (a, b) {
            (SHtml::Tag(e, i, SPos::Quoted(n, q, k, _)), SHtml::Tag(e2, i2, SPos::Quoted(n2, q2, k2, _))) =>
                if kind_tracks(k) && k == k2 && e == e2 && i == i2 && n == n2 && q == q2 {
                    Some(SHtml::Tag(e, i, SPos::Quoted(n, q, k, SUrl::AfterData)))
                } else {
                    None
                },
            _ => None,
        }
    }
}

/// `analyzeNodes`: the context after a list of nodes; `None` is a context error.
pub open spec fn analyze_nodes(p: SPolicy, st: SHtml, ns: SNodes) -> Option<SHtml>
    decreases ns,
{
    match ns {
        SNodes::Nil => Some(st),
        SNodes::Cons(h, t) => match analyze_node(p, st, *h) {
            Some(s) => analyze_nodes(p, s, *t),
            None => None,
        },
    }
}

/// `analyzeNode`.
pub open spec fn analyze_node(p: SPolicy, st: SHtml, n: SNode) -> Option<SHtml>
    decreases n,
{
    match n {
        SNode::Text(s) => html_feed(p, st, s),
        SNode::Var(_, _) => if var_allowed(p, st) { Some(var_next(st)) } else { None },
        SNode::Unsecure(_) => if st == SHtml::Data { Some(SHtml::Data) } else { None },
        SNode::If(_, t, e) => match analyze_nodes(p, st, *t) {
            None => None,
            Some(a) => match (match e {
                Some(b) => analyze_nodes(p, st, *b),
                None => Some(st),
            }) {
                None => None,
                Some(b) => join_html(a, b),
            },
        },
        SNode::Unless(_, b) => match analyze_nodes(p, st, *b) {
            None => None,
            Some(a) => join_html(a, st),
        },
        SNode::Each(_, _, b) => match analyze_nodes(p, st, *b) {
            None => None,
            Some(a) => match join_html(st, a) {
                None => None,
                Some(s1) => match analyze_nodes(p, s1, *b) {
                    None => None,
                    Some(a2) => match join_html(s1, a2) {
                        None => None,
                        Some(s2) => if s2 == s1 { Some(s1) } else { None },
                    },
                },
            },
        },
        SNode::Include(_, _) => if st == SHtml::Data { Some(SHtml::Data) } else { None },
    }
}

/// `afterNode`: the context the evaluation goes on in after a node.
pub open spec fn after_node(p: SPolicy, st: SHtml, n: SNode) -> SHtml {
    match analyze_node(p, st, n) {
        Some(s) => s,
        None => st,
    }
}

/// `eachEntry`: the context `each`'s body is evaluated in.
pub open spec fn each_entry(p: SPolicy, st: SHtml, body: SNodes) -> SHtml {
    match analyze_nodes(p, st, body) {
        Some(a) => match join_html(st, a) {
            Some(s1) => s1,
            None => st,
        },
        None => st,
    }
}

/// `partialOk`.
pub open spec fn partial_ok(p: SPolicy, body: SNodes) -> bool {
    analyze_nodes(p, SHtml::Data, body) == Some(SHtml::Data)
}

// ------------------------------------------------- what each interpolation checks

/// The check an interpolation's value takes, as the analysis leaves it.
pub ghost enum SCheck {
    /// It may not stand here.
    Forbid,
    Plain,
    Css,
    UrlHead(Seq<char>),
    UrlAfter,
}

pub open spec fn check_of(st: SHtml) -> SCheck {
    if !var_pos(st) {
        SCheck::Forbid
    } else {
        match st {
            SHtml::Tag(_, _, SPos::Quoted(_, _, AttrKind::Url, SUrl::Head(q))) => SCheck::UrlHead(q),
            SHtml::Tag(_, _, SPos::Quoted(_, _, AttrKind::Url, SUrl::AfterData)) => SCheck::UrlAfter,
            SHtml::Tag(_, _, SPos::Quoted(_, _, AttrKind::Css, _)) => SCheck::Css,
            _ => SCheck::Plain,
        }
    }
}

pub open spec fn check_ok(p: SPolicy, c: SCheck, s: Seq<char>) -> bool {
    match c {
        SCheck::Forbid => false,
        SCheck::Plain => true,
        SCheck::Css => css_ok(s),
        SCheck::UrlHead(q) => url_ok(p, Some(q), s),
        SCheck::UrlAfter => url_ok(p, None, s),
    }
}

pub proof fn lemma_check_of(p: SPolicy, st: SHtml, s: Seq<char>)
    ensures check_ok(p, check_of(st), s) == (var_pos(st) && var_ok(p, st, s)),
{
}

pub proof fn lemma_check_of_allowed(p: SPolicy, st: SHtml, s: Seq<char>)
    requires !extra_forbidden(p, st), !js_blocked(st),
    ensures check_ok(p, check_of(st), s) == (var_allowed(p, st) && var_ok(p, st, s)),
{
}

// ---------------------------------------------------------------- exec types

/// Where in a URL value (`SUrl`).
pub enum EUrl {
    Head(Vec<char>),
    AfterData,
    Done,
}

/// Where in a tag (`SPos`).
pub enum EPos {
    Name,
    Between,
    AttrName(Vec<char>),
    AfterAttrName(Vec<char>),
    BeforeValue(Vec<char>),
    Quoted(Vec<char>, Quote, AttrKind, EUrl),
    Unquoted,
}

/// The context, as the analyzer holds it (`SHtml`).
pub enum Html {
    Data,
    TagOpen,
    EndTagOpen,
    Tag(Vec<char>, bool, EPos),
    Markup(bool),
    Bogus,
    Comment(u8),
    Raw(Vec<char>, usize),
    Plaintext,
}

/// The check an interpolation's value takes (`SCheck`).
pub enum Check {
    Forbid,
    Plain,
    Css,
    UrlHead(Vec<char>),
    UrlAfter,
}

/// What the analysis leaves for the evaluation, node by node: the check of
/// each interpolation, and the same for the nodes in a block.
pub enum Ann {
    Leaf,
    Var(Check),
    If(Vec<Ann>, Option<Vec<Ann>>),
    Unless(Vec<Ann>),
    Each(Vec<Ann>),
}

/// The rules, as the code holds them (`SPolicy`): the fixed lists of spec 4.7.7, which only
/// `Default` makes (the spec fixes them), and the names and prefixes the user forbids in addition.
pub struct Policy {
    pub extra_attrs: Vec<Vec<char>>,
    pub extra_prefixes: Vec<Vec<char>>,
    pub allow_data: Vec<Vec<char>>,
    pub forbidden_attrs: Vec<Vec<char>>,
    pub forbidden_prefixes: Vec<Vec<char>>,
    pub forbidden_elem_attrs: Vec<(Vec<char>, Vec<char>)>,
    pub css_attrs: Vec<Vec<char>>,
    pub url_attrs: Vec<Vec<char>>,
    pub url_parts: Vec<Vec<char>>,
    pub schemes: Vec<Vec<char>>,
}

pub open spec fn names_view(v: Seq<Vec<char>>) -> Seq<Seq<char>> {
    Seq::new(v.len(), |i: int| v[i]@)
}

pub open spec fn pairs_view(v: Seq<(Vec<char>, Vec<char>)>) -> Seq<(Seq<char>, Seq<char>)> {
    Seq::new(v.len(), |i: int| (v[i].0@, v[i].1@))
}

pub open spec fn policy_view(p: Policy) -> SPolicy {
    SPolicy {
        extra_attrs: names_view(p.extra_attrs@),
        extra_prefixes: names_view(p.extra_prefixes@),
        allow_data: names_view(p.allow_data@),
        forbidden_attrs: names_view(p.forbidden_attrs@),
        forbidden_prefixes: names_view(p.forbidden_prefixes@),
        forbidden_elem_attrs: pairs_view(p.forbidden_elem_attrs@),
        css_attrs: names_view(p.css_attrs@),
        url_attrs: names_view(p.url_attrs@),
        url_parts: names_view(p.url_parts@),
        schemes: names_view(p.schemes@),
    }
}

pub open spec fn url_view(u: EUrl) -> SUrl {
    match u {
        EUrl::Head(q) => SUrl::Head(q@),
        EUrl::AfterData => SUrl::AfterData,
        EUrl::Done => SUrl::Done,
    }
}

pub open spec fn pos_view(p: EPos) -> SPos {
    match p {
        EPos::Name => SPos::Name,
        EPos::Between => SPos::Between,
        EPos::AttrName(n) => SPos::AttrName(n@),
        EPos::AfterAttrName(n) => SPos::AfterAttrName(n@),
        EPos::BeforeValue(n) => SPos::BeforeValue(n@),
        EPos::Quoted(n, q, k, u) => SPos::Quoted(n@, q, k, url_view(u)),
        EPos::Unquoted => SPos::Unquoted,
    }
}

pub open spec fn hview(h: Html) -> SHtml {
    match h {
        Html::Data => SHtml::Data,
        Html::TagOpen => SHtml::TagOpen,
        Html::EndTagOpen => SHtml::EndTagOpen,
        Html::Tag(name, e, p) => SHtml::Tag(name@, e, pos_view(p)),
        Html::Markup(d) => SHtml::Markup(d),
        Html::Bogus => SHtml::Bogus,
        Html::Comment(k) => SHtml::Comment(k as nat),
        Html::Raw(name, k) => SHtml::Raw(name@, k as nat),
        Html::Plaintext => SHtml::Plaintext,
    }
}

pub open spec fn opt_view(h: Option<Html>) -> Option<SHtml> {
    match h {
        Some(x) => Some(hview(x)),
        None => None,
    }
}

/// A raw text element's state stays within `</name`.
pub open spec fn hwf(h: Html) -> bool {
    match h {
        Html::Raw(name, k) => name@.len() <= 9 && k <= name@.len() + 2,
        _ => true,
    }
}

pub open spec fn check_view(c: Check) -> SCheck {
    match c {
        Check::Forbid => SCheck::Forbid,
        Check::Plain => SCheck::Plain,
        Check::Css => SCheck::Css,
        Check::UrlHead(q) => SCheck::UrlHead(q@),
        Check::UrlAfter => SCheck::UrlAfter,
    }
}

/// The annotations `a`, from the `i`th, are those of the nodes `ns`
/// analyzed from `st`.
pub open spec fn ann_list_ok(p: SPolicy, st: SHtml, ns: SNodes, a: Seq<Ann>, i: int) -> bool
    decreases ns,
{
    match ns {
        SNodes::Nil => i == a.len(),
        SNodes::Cons(h, t) => 0 <= i < a.len() && ann_node_ok(p, st, *h, a[i])
            && ann_list_ok(p, after_node(p, st, *h), *t, a, i + 1),
    }
}

pub open spec fn ann_node_ok(p: SPolicy, st: SHtml, n: SNode, a: Ann) -> bool
    decreases n,
{
    match n {
        SNode::Var(_, _) => match a {
            Ann::Var(c) => check_view(c) == check_of(st) && !extra_forbidden(p, st) && !js_blocked(st),
            _ => false,
        },
        SNode::If(_, t, e) => match a {
            Ann::If(at, ae) => ann_list_ok(p, st, *t, at@, 0) && match e {
                Some(b) => match ae {
                    Some(ab) => ann_list_ok(p, st, *b, ab@, 0),
                    None => false,
                },
                None => ae is None,
            },
            _ => false,
        },
        SNode::Unless(_, b) => match a {
            Ann::Unless(ab) => ann_list_ok(p, st, *b, ab@, 0),
            _ => false,
        },
        SNode::Each(_, _, b) => match a {
            Ann::Each(ab) => ann_list_ok(p, each_entry(p, st, *b), *b, ab@, 0),
            _ => false,
        },
        _ => true,
    }
}

// ---------------------------------------------------------------- exec: the steps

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

fn single(c: char) -> (r: Vec<char>)
    ensures r@ == seq![c],
{
    let mut v = Vec::with_capacity(16);
    v.push(c);
    proof { assert(v@ =~= seq![c]); }
    v
}

/// A copy of the characters.
pub fn copy_chars(v: &Vec<char>) -> (r: Vec<char>)
    ensures r@ == v@,
{
    let mut out: Vec<char> = Vec::with_capacity(v.len());
    let mut k = 0;
    while k < v.len()
        invariant 0 <= k <= v@.len(), out@ == v@.subrange(0, k as int),
        decreases v@.len() - k,
    {
        out.push(v[k]);
        proof { assert(out@ =~= v@.subrange(0, k as int + 1)); }
        k += 1;
    }
    proof { assert(out@ =~= v@); }
    out
}

pub fn chars_eq(a: &Vec<char>, b: &Vec<char>) -> (r: bool)
    ensures r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut k = 0;
    while k < a.len()
        invariant 0 <= k <= a@.len(), a@.len() == b@.len(), forall|j: int| 0 <= j < k ==> a@[j] == b@[j],
        decreases a@.len() - k,
    {
        if a[k] != b[k] {
            return false;
        }
        k += 1;
    }
    proof { assert(a@ =~= b@); }
    true
}

/// `lower_name(a) == x`.
pub fn lower_eq(a: &Vec<char>, x: &Vec<char>) -> (r: bool)
    ensures r == (lower_name(a@) == x@),
{
    if a.len() != x.len() {
        proof { assert(lower_name(a@).len() != x@.len()); }
        return false;
    }
    let mut k = 0;
    while k < a.len()
        invariant
            0 <= k <= a@.len(),
            a@.len() == x@.len(),
            forall|j: int| 0 <= j < k ==> lower_ascii(a@[j]) == x@[j],
        decreases a@.len() - k,
    {
        if lower_exec(a[k]) != x[k] {
            proof { assert(lower_name(a@)[k as int] != x@[k as int]); }
            return false;
        }
        k += 1;
    }
    proof { assert(lower_name(a@) =~= x@); }
    true
}

/// `is_prefix(lower_name(a), x.drop(from))`.
pub fn lower_prefix_at(a: &Vec<char>, x: &Vec<char>, from: usize) -> (r: bool)
    requires from <= x@.len(),
    ensures r == is_prefix(lower_name(a@), x@.subrange(from as int, x@.len() as int)),
{
    let ghost s = x@.subrange(from as int, x@.len() as int);
    let xl = x.len();
    if a.len() > xl - from {
        return false;
    }
    let mut k = 0;
    while k < a.len()
        invariant
            0 <= k <= a@.len(),
            xl == x@.len(),
            from + a@.len() <= xl,
            s == x@.subrange(from as int, x@.len() as int),
            forall|j: int| 0 <= j < k ==> lower_ascii(a@[j]) == s[j],
        decreases a@.len() - k,
    {
        if lower_exec(a[k]) != x[from + k] {
            proof {
                assert(s[k as int] == x@[from + k]);
                assert(s.subrange(0, a@.len() as int)[k as int] != lower_name(a@)[k as int]);
            }
            return false;
        }
        k += 1;
    }
    proof { assert(s.subrange(0, a@.len() as int) =~= lower_name(a@)); }
    true
}

/// `has_infix(lower_name(a), x)`.
pub fn lower_infix(a: &Vec<char>, x: &Vec<char>) -> (r: bool)
    ensures r == has_infix(lower_name(a@), x@),
{
    let mut i = x.len();
    let mut found = a.len() == 0;
    proof { reveal_with_fuel(has_infix_from, 1); }
    // From the end: `found` is `has_infix_from(.., i)`.
    while i > 0
        invariant
            0 <= i <= x@.len(),
            found == has_infix_from(lower_name(a@), x@, i as int),
        decreases i,
    {
        i -= 1;
        let here = lower_prefix_at(a, x, i);
        found = here || found;
    }
    found
}

pub fn in_names_exec(l: &Vec<Vec<char>>, x: &Vec<char>) -> (r: bool)
    ensures r == in_names(names_view(l@), x@, 0),
{
    let ghost lv = names_view(l@);
    let mut i = l.len();
    let mut found = false;
    while i > 0
        invariant 0 <= i <= l@.len(), lv == names_view(l@), found == in_names(lv, x@, i as int),
        decreases i,
    {
        i -= 1;
        let here = lower_eq(&l[i], x);
        found = here || found;
    }
    found
}

pub fn prefix_any_exec(l: &Vec<Vec<char>>, n: &Vec<char>, m: &Vec<char>) -> (r: bool)
    ensures r == prefix_any(names_view(l@), n@, m@, 0),
{
    let ghost lv = names_view(l@);
    let mut i = l.len();
    let mut found = false;
    proof {
        assert(n@.subrange(0, n@.len() as int) =~= n@);
        assert(m@.subrange(0, m@.len() as int) =~= m@);
    }
    while i > 0
        invariant 0 <= i <= l@.len(), lv == names_view(l@), found == prefix_any(lv, n@, m@, i as int),
            n@.subrange(0, n@.len() as int) == n@, m@.subrange(0, m@.len() as int) == m@,
        decreases i,
    {
        i -= 1;
        let a = lower_prefix_at(&l[i], n, 0);
        let b = lower_prefix_at(&l[i], m, 0);
        found = a || b || found;
    }
    found
}

pub fn elem_any_exec(l: &Vec<(Vec<char>, Vec<char>)>, e: &Vec<char>, n: &Vec<char>, m: &Vec<char>) -> (r: bool)
    ensures r == elem_any(pairs_view(l@), e@, n@, m@, 0),
{
    let ghost lv = pairs_view(l@);
    let mut i = l.len();
    let mut found = false;
    while i > 0
        invariant 0 <= i <= l@.len(), lv == pairs_view(l@), found == elem_any(lv, e@, n@, m@, i as int),
        decreases i,
    {
        i -= 1;
        let here = lower_eq(&l[i].0, e) && (lower_eq(&l[i].1, n) || lower_eq(&l[i].1, m));
        found = here || found;
    }
    found
}

pub fn part_any_exec(l: &Vec<Vec<char>>, m: &Vec<char>) -> (r: bool)
    ensures r == part_any(names_view(l@), m@, 0),
{
    let ghost lv = names_view(l@);
    let mut i = l.len();
    let mut found = false;
    while i > 0
        invariant 0 <= i <= l@.len(), lv == names_view(l@), found == part_any(lv, m@, i as int),
        decreases i,
    {
        i -= 1;
        let here = lower_infix(&l[i], m);
        found = here || found;
    }
    found
}

/// The characters of `v` from `from`.
fn chars_from(v: &Vec<char>, from: usize) -> (r: Vec<char>)
    requires from <= v@.len(),
    ensures r@ == v@.subrange(from as int, v@.len() as int),
{
    let mut out: Vec<char> = Vec::with_capacity(v.len() - from);
    let mut k = from;
    while k < v.len()
        invariant from <= k <= v@.len(), out@ == v@.subrange(from as int, k as int),
        decreases v@.len() - k,
    {
        out.push(v[k]);
        proof { assert(out@ =~= v@.subrange(from as int, k as int + 1)); }
        k += 1;
    }
    out
}

pub fn compare_name_exec(n: &Vec<char>) -> (r: Vec<char>)
    ensures r@ == compare_name(n@),
{
    if n.len() >= 5 && eq_lit(n, 0, 5, &['d', 'a', 't', 'a', '-']) {
        return chars_from(n, 5);
    }
    proof {
        if is_prefix(data_dash(), n@) {
            assert(n@.subrange(0, 5) =~= data_dash());
        }
    }
    let mut k = 0;
    while k < n.len()
        invariant 0 <= k <= n@.len(), colon_from(n@, 0) == colon_from(n@, k as int), !is_prefix(data_dash(), n@),
        decreases n@.len() - k,
    {
        if n[k] == ':' {
            return chars_from(n, k + 1);
        }
        k += 1;
    }
    copy_chars(n)
}

pub fn attr_kind_exec(p: &Policy, e: &Vec<char>, n: &Vec<char>) -> (r: AttrKind)
    ensures r == attr_kind(policy_view(*p), e@, n@),
{
    let m = compare_name_exec(n);
    let is_css = in_names_exec(&p.css_attrs, n) || in_names_exec(&p.css_attrs, &m);
    let xmlns = n.len() >= 6 && eq_lit(n, 0, 6, &['x', 'm', 'l', 'n', 's', ':']);
    proof {
        if is_prefix(xmlns_colon(), n@) {
            assert(n@.subrange(0, 6) =~= xmlns_colon());
        }
    }
    let is_url = in_names_exec(&p.url_attrs, n) || in_names_exec(&p.url_attrs, &m) || part_any_exec(&p.url_parts, &m)
        || xmlns;
    let js = elem_any_exec(&p.forbidden_elem_attrs, e, n, &m) || in_names_exec(&p.forbidden_attrs, n)
        || in_names_exec(&p.forbidden_attrs, &m) || prefix_any_exec(&p.forbidden_prefixes, n, &m);
    if js && !(has_data_dash_exec(n) && in_names_exec(&p.allow_data, n)) {
        AttrKind::Forbidden
    } else if is_url {
        AttrKind::Url
    } else if is_css {
        AttrKind::Css
    } else {
        AttrKind::Plain
    }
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
        || eq_lit(w, 0, n, &['n', 'o', 'f', 'r', 'a', 'm', 'e', 's']);
    proof { assert(w@.subrange(0, n as int) =~= w@); }
    r
}

fn close_tag_exec(name: Vec<char>, is_end: bool) -> (r: Html)
    ensures hview(r) == close_tag(name@, is_end), hwf(r),
{
    if is_end {
        return Html::Data;
    }
    let n = name.len();
    let plain = eq_lit(&name, 0, n, &['p', 'l', 'a', 'i', 'n', 't', 'e', 'x', 't']);
    proof { assert(name@.subrange(0, n as int) =~= name@); }
    if plain {
        Html::Plaintext
    } else if is_raw_tag_exec(&name) {
        Html::Raw(name, 0)
    } else {
        Html::Data
    }
}

fn between_exec(name: Vec<char>, is_end: bool, c: char) -> (r: Html)
    ensures hview(r) == between_step(name@, is_end, c), hwf(r),
{
    if is_html_ws_exec(c) || c == '/' {
        Html::Tag(name, is_end, EPos::Between)
    } else if c == '>' {
        close_tag_exec(name, is_end)
    } else {
        Html::Tag(name, is_end, EPos::AttrName(single(lower_exec(c))))
    }
}

fn is_url_term_exec(c: char) -> (r: bool)
    ensures r == is_url_term(c),
{
    c == '/' || c == '\\' || c == '?' || c == '#'
}

fn url_step_exec(u: EUrl, c: char) -> (r: Option<EUrl>)
    ensures
        match r {
            Some(x) => url_step(url_view(u), c) == Some(url_view(x)),
            None => url_step(url_view(u), c) is None,
        },
{
    if c == '\t' || c == '\n' || c == '\r' {
        return Some(u);
    }
    match u {
        EUrl::Head(mut q) => {
            if q.len() == 0 && (c as u32) <= 0x20 {
                Some(EUrl::Head(q))
            } else if is_url_term_exec(c) || c == ':' {
                Some(EUrl::Done)
            } else if c == '&' {
                None
            } else {
                q.push(lower_exec(c));
                Some(EUrl::Head(q))
            }
        }
        EUrl::AfterData => {
            if is_url_term_exec(c) {
                Some(EUrl::Done)
            } else if c == ':' || c == '&' {
                None
            } else {
                Some(EUrl::AfterData)
            }
        }
        EUrl::Done => Some(EUrl::Done),
    }
}

fn is_url_kind(k: AttrKind) -> (r: bool)
    ensures r == kind_tracks(k),
{
    matches!(k, AttrKind::Url)
}

fn kind_eq(a: AttrKind, b: AttrKind) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (AttrKind::Forbidden, AttrKind::Forbidden) => true,
        (AttrKind::Css, AttrKind::Css) => true,
        (AttrKind::Url, AttrKind::Url) => true,
        (AttrKind::Plain, AttrKind::Plain) => true,
        _ => false,
    }
}

fn quote_eq(a: Quote, b: Quote) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (Quote::Dq, Quote::Dq) => true,
        (Quote::Sq, Quote::Sq) => true,
        _ => false,
    }
}

fn tag_step_exec(p: &Policy, name: Vec<char>, is_end: bool, pos: EPos, c: char) -> (r: Option<Html>)
    ensures
        tag_step(policy_view(*p), name@, is_end, pos_view(pos), c) == opt_view(r),
        r is Some ==> hwf(r->Some_0),
{
    match pos {
        EPos::Name => Some(
            if is_html_ws_exec(c) || c == '/' { Html::Tag(name, is_end, EPos::Between) }
            else if c == '>' { close_tag_exec(name, is_end) }
            else {
                let mut nm = name;
                nm.push(lower_exec(c));
                Html::Tag(nm, is_end, EPos::Name)
            }),
        EPos::Between => Some(between_exec(name, is_end, c)),
        EPos::AttrName(mut n) => Some(
            if is_html_ws_exec(c) { Html::Tag(name, is_end, EPos::AfterAttrName(n)) }
            else if c == '/' { Html::Tag(name, is_end, EPos::Between) }
            else if c == '>' { close_tag_exec(name, is_end) }
            else if c == '=' { Html::Tag(name, is_end, EPos::BeforeValue(n)) }
            else { n.push(lower_exec(c)); Html::Tag(name, is_end, EPos::AttrName(n)) }),
        EPos::AfterAttrName(n) => Some(
            if is_html_ws_exec(c) { Html::Tag(name, is_end, EPos::AfterAttrName(n)) }
            else if c == '/' { Html::Tag(name, is_end, EPos::Between) }
            else if c == '>' { close_tag_exec(name, is_end) }
            else if c == '=' { Html::Tag(name, is_end, EPos::BeforeValue(n)) }
            else { Html::Tag(name, is_end, EPos::AttrName(single(lower_exec(c)))) }),
        EPos::BeforeValue(n) => Some(
            if is_html_ws_exec(c) { Html::Tag(name, is_end, EPos::BeforeValue(n)) }
            else if c == '"' || c == '\'' {
                let k = attr_kind_exec(p, &name, &n);
                let q = if c == '"' { Quote::Dq } else { Quote::Sq };
                let empty: Vec<char> = Vec::with_capacity(16);
                proof { assert(empty@ =~= Seq::<char>::empty()); }
                Html::Tag(name, is_end, EPos::Quoted(n, q, k, EUrl::Head(empty)))
            }
            else if c == '>' { close_tag_exec(name, is_end) }
            else { Html::Tag(name, is_end, EPos::Unquoted) }),
        EPos::Quoted(n, q, k, u) => {
            let qc = match q { Quote::Dq => '"', Quote::Sq => '\'' };
            if c == qc {
                Some(Html::Tag(name, is_end, EPos::Between))
            } else if is_url_kind(k) {
                match url_step_exec(u, c) {
                    Some(u2) => Some(Html::Tag(name, is_end, EPos::Quoted(n, q, k, u2))),
                    None => None,
                }
            } else {
                Some(Html::Tag(name, is_end, EPos::Quoted(n, q, k, u)))
            }
        }
        EPos::Unquoted => Some(
            if is_html_ws_exec(c) { Html::Tag(name, is_end, EPos::Between) }
            else if c == '>' { close_tag_exec(name, is_end) }
            else { Html::Tag(name, is_end, EPos::Unquoted) }),
    }
}

fn raw_step_exec(name: Vec<char>, k: usize, c: char) -> (r: Html)
    requires name@.len() <= 9, k <= name@.len() + 2,
    ensures hview(r) == raw_step(name@, k as nat, c), hwf(r),
{
    let n = name.len();
    if k < n + 2 {
        let pc = if k == 0 { '<' } else if k == 1 { '/' } else { name[k - 2] };
        if lower_exec(c) == pc {
            Html::Raw(name, k + 1)
        } else if c == '<' {
            Html::Raw(name, 1)
        } else {
            Html::Raw(name, 0)
        }
    } else if is_html_ws_exec(c) || c == '/' {
        Html::Tag(name, true, EPos::Between)
    } else if c == '>' {
        Html::Data
    } else if c == '<' {
        Html::Raw(name, 1)
    } else {
        Html::Raw(name, 0)
    }
}

fn comment_exec(k: u8, c: char) -> (r: Html)
    ensures hview(r) == comment_step(k as nat, c), hwf(r),
{
    if k == 0 {
        if c == '-' { Html::Comment(1) } else if c == '>' { Html::Data } else { Html::Comment(2) }
    } else if k == 1 {
        if c == '-' { Html::Comment(4) } else if c == '>' { Html::Data } else { Html::Comment(2) }
    } else if k == 3 {
        if c == '-' { Html::Comment(4) } else { Html::Comment(2) }
    } else if k == 4 {
        if c == '>' { Html::Data } else if c == '!' { Html::Comment(5) }
        else if c == '-' { Html::Comment(4) } else { Html::Comment(2) }
    } else if k == 5 {
        if c == '-' { Html::Comment(3) } else if c == '>' { Html::Data } else { Html::Comment(2) }
    } else {
        if c == '-' { Html::Comment(3) } else { Html::Comment(2) }
    }
}

/// `htmlStep`.
pub fn step_exec(p: &Policy, h: Html, c: char) -> (r: Option<Html>)
    requires hwf(h),
    ensures
        html_step(policy_view(*p), hview(h), c) == opt_view(r),
        r is Some ==> hwf(r->Some_0),
{
    match h {
        Html::Data => Some(if c == '<' { Html::TagOpen } else { Html::Data }),
        Html::TagOpen => Some(
            if is_alpha_exec(c) { Html::Tag(single(lower_exec(c)), false, EPos::Name) }
            else if c == '/' { Html::EndTagOpen }
            else if c == '!' { Html::Markup(false) }
            else if c == '?' { Html::Bogus }
            else if c == '<' { Html::TagOpen }
            else { Html::Data }),
        Html::EndTagOpen => Some(
            if is_alpha_exec(c) { Html::Tag(single(lower_exec(c)), true, EPos::Name) }
            else if c == '>' { Html::Data }
            else { Html::Bogus }),
        Html::Markup(dash) => Some(
            if c == '-' { if dash { Html::Comment(0) } else { Html::Markup(true) } }
            else if c == '>' { Html::Data }
            else { Html::Bogus }),
        Html::Bogus => Some(if c == '>' { Html::Data } else { Html::Bogus }),
        Html::Comment(k) => Some(comment_exec(k, c)),
        Html::Raw(name, k) => Some(raw_step_exec(name, k, c)),
        Html::Plaintext => Some(Html::Plaintext),
        Html::Tag(name, is_end, pos) => tag_step_exec(p, name, is_end, pos, c),
    }
}

// ---------------------------------------------------------------- exec: feeding text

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
pub open spec fn quiet(p: SPolicy, st: SHtml, stop: char) -> bool {
    forall|c: char| c != stop ==> #[trigger] html_step(p, st, c) == Some(st)
}

pub proof fn lemma_feed_quiet(p: SPolicy, st: SHtml, stop: char, t: Seq<char>)
    requires quiet(p, st, stop), forall|i: int| 0 <= i < t.len() ==> t[i] != stop,
    ensures html_feed(p, st, t) == Some(st),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_feed_quiet(p, st, stop, t.drop_last());
        assert(t.last() != stop);
    }
}

/// The one character that can change the context, where there is one: then
/// the text up to it can be passed over without reading it.
fn quiet_stop(_p: &Policy, h: &Html) -> (r: Option<u8>)
    ensures r is Some ==> r->Some_0 < 128 && quiet(policy_view(*_p), hview(*h), r->Some_0 as char),
{
    match h {
        Html::Data => Some(b'<'),
        Html::Bogus => Some(b'>'),
        Html::Comment(k) => if *k == 2 { Some(b'-') } else { None },
        Html::Raw(_, k) => {
            if *k == 0 {
                proof {
                    assert forall|c: char| c != '<' implies
                        #[trigger] html_step(policy_view(*_p), hview(*h), c) == Some(hview(*h)) by {
                        assert(lower_ascii(c) != '<');
                    }
                }
                Some(b'<')
            } else {
                None
            }
        }
        Html::Tag(_, _, EPos::Quoted(_, q, k, u)) => {
            if !is_url_kind(*k) || matches!(u, EUrl::Done) {
                proof {
                    let st = hview(*h);
                    let qc = quote_char(*q);
                    assert forall|c: char| c != qc implies
                        #[trigger] html_step(policy_view(*_p), st, c) == Some(st) by {
                        if kind_tracks(*k) {
                            assert(url_view(*u) == SUrl::Done);
                        }
                    }
                }
                match q {
                    Quote::Dq => Some(b'"'),
                    Quote::Sq => Some(b'\''),
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `htmlFeed`: the context after the text `s`.
pub fn feed_exec(p: &Policy, h: Html, s: &str) -> (r: Option<Html>)
    requires hwf(h),
    ensures
        html_feed(policy_view(*p), hview(h), s@) == opt_view(r),
        r is Some ==> hwf(r->Some_0),
{
    let ghost pv = policy_view(*p);
    let ghost st = hview(h);
    let ghost mut read: Seq<char> = Seq::empty();
    let mut cur = h;
    let mut rest = s;
    proof { assert(html_feed(pv, st, read) == Some(st)); }
    loop
        invariant
            pv == policy_view(*p),
            st == hview(h),
            read + rest@ == s@,
            hwf(cur),
            html_feed(pv, st, read) == Some(hview(cur)),
        decreases rest@.len(),
    {
        if matches!(cur, Html::Plaintext) {
            proof {
                assert(hview(cur) == SHtml::Plaintext);
                lemma_plaintext(pv, rest@);
                lemma_html_feed_append(pv, st, read, rest@);
                assert(read + rest@ == s@);
            }
            return Some(cur);
        }
        if let Some(stop) = quiet_stop(p, &cur) {
            let (_quiet_part, after) = split_before(rest, stop);
            proof {
                lemma_feed_quiet(pv, hview(cur), stop as char, _quiet_part@);
                lemma_html_feed_append(pv, st, read, _quiet_part@);
                assert(read + _quiet_part@ + after@ =~= read + rest@);
                read = read + _quiet_part@;
            }
            rest = after;
        }
        match split_first(rest) {
            None => {
                proof {
                    assert(read + rest@ =~= read);
                    assert(read == s@);
                }
                return Some(cur);
            }
            Some((c, after)) => {
                let ghost before = hview(cur);
                proof {
                    lemma_html_feed_push(pv, st, read, c);
                    assert(read.push(c) + after@ =~= read + rest@);
                }
                match step_exec(p, cur, c) {
                    None => {
                        proof {
                            assert(html_step(pv, before, c) is None);
                            assert(html_feed(pv, st, read.push(c)) is None);
                            lemma_html_feed_append(pv, st, read.push(c), after@);
                            assert(read.push(c) + after@ == s@);
                        }
                        return None;
                    }
                    Some(nx) => {
                        proof {
                            lemma_html_feed_push(pv, st, read, c);
                            assert(read.push(c) + after@ =~= read + rest@);
                            read = read.push(c);
                        }
                        cur = nx;
                    }
                }
                rest = after;
            }
        }
    }
}

/// Text after `plaintext` changes nothing.
pub proof fn lemma_plaintext(p: SPolicy, t: Seq<char>)
    ensures html_feed(p, SHtml::Plaintext, t) == Some(SHtml::Plaintext),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_plaintext(p, t.drop_last());
    }
}

/// A failed feed stays failed.
pub proof fn lemma_feed_none(p: SPolicy, st: SHtml, a: Seq<char>, b: Seq<char>)
    requires html_feed(p, st, a) is None,
    ensures html_feed(p, st, a + b) is None,
{
    lemma_html_feed_append(p, st, a, b);
}

// ---------------------------------------------------------------- exec: states

pub fn url_clone(u: &EUrl) -> (r: EUrl)
    ensures url_view(r) == url_view(*u),
{
    match u {
        EUrl::Head(q) => EUrl::Head(copy_chars(q)),
        EUrl::AfterData => EUrl::AfterData,
        EUrl::Done => EUrl::Done,
    }
}

pub fn hclone(h: &Html) -> (r: Html)
    ensures hview(r) == hview(*h), hwf(*h) ==> hwf(r),
{
    match h {
        Html::Data => Html::Data,
        Html::TagOpen => Html::TagOpen,
        Html::EndTagOpen => Html::EndTagOpen,
        Html::Tag(name, e, pos) => {
            let p2 = match pos {
                EPos::Name => EPos::Name,
                EPos::Between => EPos::Between,
                EPos::AttrName(n) => EPos::AttrName(copy_chars(n)),
                EPos::AfterAttrName(n) => EPos::AfterAttrName(copy_chars(n)),
                EPos::BeforeValue(n) => EPos::BeforeValue(copy_chars(n)),
                EPos::Quoted(n, q, k, u) => EPos::Quoted(copy_chars(n), *q, *k, url_clone(u)),
                EPos::Unquoted => EPos::Unquoted,
            };
            Html::Tag(copy_chars(name), *e, p2)
        }
        Html::Markup(d) => Html::Markup(*d),
        Html::Bogus => Html::Bogus,
        Html::Comment(k) => Html::Comment(*k),
        Html::Raw(name, k) => Html::Raw(copy_chars(name), *k),
        Html::Plaintext => Html::Plaintext,
    }
}

fn url_eq(a: &EUrl, b: &EUrl) -> (r: bool)
    ensures r == (url_view(*a) == url_view(*b)),
{
    match (a, b) {
        (EUrl::Head(x), EUrl::Head(y)) => chars_eq(x, y),
        (EUrl::AfterData, EUrl::AfterData) => true,
        (EUrl::Done, EUrl::Done) => true,
        _ => false,
    }
}

fn pos_eq(a: &EPos, b: &EPos) -> (r: bool)
    ensures r == (pos_view(*a) == pos_view(*b)),
{
    match (a, b) {
        (EPos::Name, EPos::Name) => true,
        (EPos::Between, EPos::Between) => true,
        (EPos::AttrName(x), EPos::AttrName(y)) => chars_eq(x, y),
        (EPos::AfterAttrName(x), EPos::AfterAttrName(y)) => chars_eq(x, y),
        (EPos::BeforeValue(x), EPos::BeforeValue(y)) => chars_eq(x, y),
        (EPos::Quoted(n, q, k, u), EPos::Quoted(n2, q2, k2, u2)) =>
            quote_eq(*q, *q2) && kind_eq(*k, *k2) && chars_eq(n, n2) && url_eq(u, u2),
        (EPos::Unquoted, EPos::Unquoted) => true,
        _ => false,
    }
}

pub fn heq(a: &Html, b: &Html) -> (r: bool)
    ensures r == (hview(*a) == hview(*b)),
{
    match (a, b) {
        (Html::Data, Html::Data) => true,
        (Html::TagOpen, Html::TagOpen) => true,
        (Html::EndTagOpen, Html::EndTagOpen) => true,
        (Html::Tag(n, e, p), Html::Tag(n2, e2, p2)) => *e == *e2 && chars_eq(n, n2) && pos_eq(p, p2),
        (Html::Markup(d), Html::Markup(d2)) => *d == *d2,
        (Html::Bogus, Html::Bogus) => true,
        (Html::Comment(k), Html::Comment(k2)) => *k == *k2,
        (Html::Raw(n, k), Html::Raw(n2, k2)) => *k == *k2 && chars_eq(n, n2),
        (Html::Plaintext, Html::Plaintext) => true,
        _ => false,
    }
}

fn is_data(h: &Html) -> (r: bool)
    ensures r == (hview(*h) == SHtml::Data),
{
    matches!(h, Html::Data)
}

/// `joinHtml`.
pub fn join_exec(a: Html, b: &Html) -> (r: Option<Html>)
    requires hwf(a),
    ensures
        join_html(hview(a), hview(*b)) == opt_view(r),
        r is Some ==> hwf(r->Some_0),
{
    if heq(&a, b) {
        return Some(a);
    }
    match (a, b) {
        (Html::Tag(e, i, EPos::Quoted(n, q, k, _)), Html::Tag(e2, i2, EPos::Quoted(n2, q2, k2, _))) => {
            if is_url_kind(k) && kind_eq(k, *k2) && i == *i2 && quote_eq(q, *q2) && chars_eq(&e, e2) && chars_eq(&n, n2) {
                Some(Html::Tag(e, i, EPos::Quoted(n, q, k, EUrl::AfterData)))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn var_pos_exec(h: &Html) -> (r: bool)
    ensures r == var_pos(hview(*h)),
{
    match h {
        Html::Data | Html::Bogus | Html::Plaintext => true,
        Html::Raw(name, k) => {
            let n = name.len();
            let r = *k == 0 && !eq_lit(name, 0, n, &['s', 'c', 'r', 'i', 'p', 't']) && !eq_lit(name, 0, n, &['s', 't', 'y', 'l', 'e']);
            proof { assert(name@.subrange(0, n as int) =~= name@); }
            r
        }
        Html::Tag(_, _, EPos::Quoted(_, _, _, _)) => true,
        _ => false,
    }
}

/// `is_prefix(data_dash(), n)`.
fn has_data_dash_exec(n: &Vec<char>) -> (r: bool)
    ensures r == is_prefix(data_dash(), n@),
{
    if n.len() >= 5 && eq_lit(n, 0, 5, &['d', 'a', 't', 'a', '-']) {
        proof { assert(n@.subrange(0, 5) =~= data_dash()); }
        true
    } else {
        proof {
            if is_prefix(data_dash(), n@) {
                assert(n@.subrange(0, 5) =~= data_dash());
            }
        }
        false
    }
}

fn js_blocked_exec(h: &Html) -> (r: bool)
    ensures r == js_blocked(hview(*h)),
{
    match h {
        Html::Tag(_, _, EPos::Quoted(_, _, AttrKind::Forbidden, _)) => true,
        _ => false,
    }
}

fn extra_forbidden_exec(p: &Policy, h: &Html) -> (r: bool)
    ensures r == extra_forbidden(policy_view(*p), hview(*h)),
{
    match h {
        Html::Tag(_, _, EPos::Quoted(n, _, _, _)) => {
            let m = compare_name_exec(n);
            in_names_exec(&p.extra_attrs, n) || in_names_exec(&p.extra_attrs, &m)
                || prefix_any_exec(&p.extra_prefixes, n, &m)
        }
        _ => false,
    }
}

fn var_allowed_exec(p: &Policy, h: &Html) -> (r: bool)
    ensures r == var_allowed(policy_view(*p), hview(*h)),
{
    var_pos_exec(h) && !js_blocked_exec(h) && !extra_forbidden_exec(p, h)
}

/// The check of an interpolation standing in `h` (`check_of`).
fn check_exec(h: &Html) -> (r: Check)
    ensures check_view(r) == check_of(hview(*h)),
{
    if !var_pos_exec(h) {
        return Check::Forbid;
    }
    match h {
        Html::Tag(_, _, EPos::Quoted(_, _, AttrKind::Url, EUrl::Head(q))) => Check::UrlHead(copy_chars(q)),
        Html::Tag(_, _, EPos::Quoted(_, _, AttrKind::Url, EUrl::AfterData)) => Check::UrlAfter,
        Html::Tag(_, _, EPos::Quoted(_, _, AttrKind::Css, _)) => Check::Css,
        _ => Check::Plain,
    }
}

/// `varNext`.
fn var_next_exec(h: Html) -> (r: Html)
    requires hwf(h),
    ensures hview(r) == var_next(hview(h)), hwf(r),
{
    match h {
        Html::Tag(e, i, EPos::Quoted(n, q, AttrKind::Url, EUrl::Head(_))) =>
            Html::Tag(e, i, EPos::Quoted(n, q, AttrKind::Url, EUrl::AfterData)),
        other => other,
    }
}

// ---------------------------------------------------------------- exec: the analysis

/// The nodes from the `i`th to the `n`th of `ns`, read from `st`, have the
/// annotations `a` (up to `n`).
pub open spec fn walk_ok(p: SPolicy, st: SHtml, ns: SNodes, a: Seq<Ann>, i: int, n: int) -> bool
    decreases ns,
{
    if i >= n {
        true
    } else {
        match ns {
            SNodes::Nil => false,
            SNodes::Cons(h, t) => 0 <= i < a.len() && ann_node_ok(p, st, *h, a[i])
                && walk_ok(p, after_node(p, st, *h), *t, a, i + 1, n),
        }
    }
}

/// Where the walk from the `i`th node to the `n`th leaves: the context and the nodes left.
pub open spec fn walk_rest(p: SPolicy, st: SHtml, ns: SNodes, i: int, n: int) -> (SHtml, SNodes)
    decreases ns,
{
    if i >= n {
        (st, ns)
    } else {
        match ns {
            SNodes::Nil => (st, ns),
            SNodes::Cons(h, t) => walk_rest(p, after_node(p, st, *h), *t, i + 1, n),
        }
    }
}

proof fn lemma_walk_push(p: SPolicy, st: SHtml, ns: SNodes, a: Seq<Ann>, x: Ann, i: int, n: int)
    requires walk_ok(p, st, ns, a, i, n),
    ensures walk_ok(p, st, ns, a.push(x), i, n),
    decreases ns,
{
    if i < n {
        if let SNodes::Cons(h, t) = ns {
            assert(a.push(x)[i] == a[i]);
            lemma_walk_push(p, after_node(p, st, *h), *t, a, x, i + 1, n);
        }
    }
}

proof fn lemma_walk_step(p: SPolicy, st: SHtml, ns: SNodes, a: Seq<Ann>, x: Ann, i: int, n: int)
    requires
        0 <= i <= n,
        a.len() == n,
        walk_ok(p, st, ns, a, i, n),
        walk_rest(p, st, ns, i, n).1 is Cons,
        ann_node_ok(p, walk_rest(p, st, ns, i, n).0, *walk_rest(p, st, ns, i, n).1->Cons_0, x),
    ensures
        walk_ok(p, st, ns, a.push(x), i, n + 1),
        walk_rest(p, st, ns, i, n + 1) == (
            after_node(p, walk_rest(p, st, ns, i, n).0, *walk_rest(p, st, ns, i, n).1->Cons_0),
            *walk_rest(p, st, ns, i, n).1->Cons_1,
        ),
    decreases ns,
{
    reveal_with_fuel(walk_ok, 2);
    reveal_with_fuel(walk_rest, 2);
    match ns {
        SNodes::Nil => {}
        SNodes::Cons(h, t) => {
            if i < n {
                assert(a.push(x)[i] == a[i]);
                lemma_walk_step(p, after_node(p, st, *h), *t, a, x, i + 1, n);
            } else {
                assert(a.push(x)[i] == x);
                assert(walk_rest(p, after_node(p, st, *h), *t, i + 1, n + 1) == (after_node(p, st, *h), *t));
            }
        }
    }
}

proof fn lemma_walk_done(p: SPolicy, st: SHtml, ns: SNodes, a: Seq<Ann>, i: int, n: int)
    requires
        0 <= i <= n,
        a.len() == n,
        walk_ok(p, st, ns, a, i, n),
        walk_rest(p, st, ns, i, n).1 is Nil,
    ensures ann_list_ok(p, st, ns, a, i),
    decreases ns,
{
    match ns {
        SNodes::Nil => {}
        SNodes::Cons(h, t) => {
            lemma_walk_done(p, after_node(p, st, *h), *t, a, i + 1, n);
        }
    }
}

/// The analysis of the nodes walked so far succeeded: what is left decides it.
proof fn lemma_walk_analyze(p: SPolicy, st: SHtml, ns: SNodes, i: int, n: int)
    requires walk_analyzed(p, st, ns, i, n),
    ensures analyze_nodes(p, st, ns) == analyze_nodes(p, walk_rest(p, st, ns, i, n).0, walk_rest(p, st, ns, i, n).1),
    decreases ns,
{
    if i < n {
        if let SNodes::Cons(h, t) = ns {
            lemma_walk_analyze(p, after_node(p, st, *h), *t, i + 1, n);
        }
    }
}

/// Every node walked over is analyzed without error.
pub open spec fn walk_analyzed(p: SPolicy, st: SHtml, ns: SNodes, i: int, n: int) -> bool
    decreases ns,
{
    if i >= n {
        true
    } else {
        match ns {
            SNodes::Nil => true,
            SNodes::Cons(h, t) => analyze_node(p, st, *h) is Some
                && walk_analyzed(p, after_node(p, st, *h), *t, i + 1, n),
        }
    }
}

proof fn lemma_walk_analyzed_step(p: SPolicy, st: SHtml, ns: SNodes, i: int, n: int)
    requires
        0 <= i <= n,
        walk_analyzed(p, st, ns, i, n),
        walk_rest(p, st, ns, i, n).1 is Cons,
        analyze_node(p, walk_rest(p, st, ns, i, n).0, *walk_rest(p, st, ns, i, n).1->Cons_0) is Some,
    ensures walk_analyzed(p, st, ns, i, n + 1),
    decreases ns,
{
    reveal_with_fuel(walk_analyzed, 2);
    reveal_with_fuel(walk_rest, 2);
    if let SNodes::Cons(h, t) = ns {
        if i < n {
            lemma_walk_analyzed_step(p, after_node(p, st, *h), *t, i + 1, n);
        }
    }
}

/// `analyzeNodes`, with the annotations of the nodes.
pub fn analyze_list(p: &Policy, st: Html, ns: &Nodes) -> (r: Option<(Html, Vec<Ann>)>)
    requires hwf(st),
    ensures
        match r {
            None => analyze_nodes(policy_view(*p), hview(st), view_nodes(*ns)) is None,
            Some((h, a)) => analyze_nodes(policy_view(*p), hview(st), view_nodes(*ns)) == Some(hview(h))
                && hwf(h) && ann_list_ok(policy_view(*p), hview(st), view_nodes(*ns), a@, 0),
        },
    decreases *ns, 0int,
{
    let ghost pv = policy_view(*p);
    let ghost st0 = hview(st);
    let ghost all = view_nodes(*ns);
    let mut anns: Vec<Ann> = Vec::new();
    let mut cur_h = st;
    let mut cur: &Nodes = ns;
    loop
        invariant
            pv == policy_view(*p),
            all == view_nodes(*ns),
            st0 == hview(st),
            hwf(cur_h),
            *cur == *ns || decreases_to!(*ns => *cur),
            walk_ok(pv, st0, all, anns@, 0, anns@.len() as int),
            walk_analyzed(pv, st0, all, 0, anns@.len() as int),
            walk_rest(pv, st0, all, 0, anns@.len() as int) == (hview(cur_h), view_nodes(*cur)),
        decreases *cur,
    {
        let ghost n = anns@.len() as int;
        match cur {
            Nodes::Nil => {
                proof {
                    assert(view_nodes(*cur) == SNodes::Nil);
                    lemma_walk_done(pv, st0, all, anns@, 0, n);
                    lemma_walk_analyze(pv, st0, all, 0, n);
                }
                return Some((cur_h, anns));
            }
            Nodes::Cons(h, t) => {
                proof {
                    assert(decreases_to!(*cur => **h));
                    assert(decreases_to!(*ns => **h));
                    assert(view_nodes(*cur) == SNodes::Cons(Box::new(view_node(**h)), Box::new(view_nodes(**t))));
                }
                let ghost h_before = hview(cur_h);
                match analyze_one(p, cur_h, &**h) {
                    None => {
                        proof { lemma_walk_analyze(pv, st0, all, 0, n); }
                        return None;
                    }
                    Some((h2, a)) => {
                        proof {
                            lemma_walk_step(pv, st0, all, anns@, a, 0, n);
                            lemma_walk_analyzed_step(pv, st0, all, 0, n);
                            assert(decreases_to!(*cur => **t));
                            assert(decreases_to!(*ns => **t));
                        }
                        anns.push(a);
                        cur_h = h2;
                        cur = &**t;
                    }
                }
            }
        }
    }
}

/// `analyzeNode`, with the node's annotation.
pub fn analyze_one(p: &Policy, st: Html, n: &Node) -> (r: Option<(Html, Ann)>)
    requires hwf(st),
    ensures
        match r {
            None => analyze_node(policy_view(*p), hview(st), view_node(*n)) is None,
            Some((h, a)) => analyze_node(policy_view(*p), hview(st), view_node(*n)) == Some(hview(h))
                && hwf(h) && ann_node_ok(policy_view(*p), hview(st), view_node(*n), a),
        },
    decreases *n, 1int,
{
    let ghost pv = policy_view(*p);
    match n {
        Node::Text(s) => match feed_exec(p, st, s.as_str()) {
            Some(h) => Some((h, Ann::Leaf)),
            None => None,
        },
        Node::Var(_, _) => {
            if !var_allowed_exec(p, &st) {
                return None;
            }
            let c = check_exec(&st);
            Some((var_next_exec(st), Ann::Var(c)))
        }
        Node::Unsecure(_) | Node::Include(_, _) => {
            if is_data(&st) { Some((Html::Data, Ann::Leaf)) } else { None }
        }
        Node::If(_, t, e) => {
            let st2 = hclone(&st);
            let (a, at) = match analyze_list(p, st2, &**t) {
                Some(x) => x,
                None => return None,
            };
            let (b, ae) = match e {
                Some(eb) => match analyze_list(p, st, &**eb) {
                    Some((b, ab)) => (b, Some(ab)),
                    None => return None,
                },
                None => (st, None),
            };
            match join_exec(a, &b) {
                Some(j) => Some((j, Ann::If(at, ae))),
                None => None,
            }
        }
        Node::Unless(_, b) => {
            let st2 = hclone(&st);
            let (a, ab) = match analyze_list(p, st2, &**b) {
                Some(x) => x,
                None => return None,
            };
            match join_exec(a, &st) {
                Some(j) => Some((j, Ann::Unless(ab))),
                None => None,
            }
        }
        Node::Each(_, _, b) => {
            let st2 = hclone(&st);
            let (a, ab) = match analyze_list(p, st2, &**b) {
                Some(x) => x,
                None => return None,
            };
            let st0 = hclone(&st);
            let s1 = match join_exec(st, &a) {
                Some(s1) => s1,
                None => return None,
            };
            // `a` read from `st`: if `s1` is `st`, the second reading is the first.
            if heq(&s1, &st0) {
                proof {
                    let sb = view_nodes(**b);
                    assert(analyze_nodes(pv, hview(s1), sb) == Some(hview(a)));
                    assert(join_html(hview(s1), hview(a)) == Some(hview(s1)));
                    assert(each_entry(pv, hview(st0), sb) == hview(s1));
                }
                return Some((s1, Ann::Each(ab)));
            }
            let st_again = hclone(&s1);
            let (a2, ab2) = match analyze_list(p, st_again, &**b) {
                Some(x) => x,
                None => return None,
            };
            let s2 = match join_exec(a2, &s1) {
                Some(s2) => s2,
                None => {
                    proof { lemma_join_comm(hview(s1), analyze_nodes(pv, hview(s1), view_nodes(**b))->Some_0); }
                    return None;
                }
            };
            proof { lemma_join_comm(hview(s1), analyze_nodes(pv, hview(s1), view_nodes(**b))->Some_0); }
            if heq(&s2, &s1) {
                Some((s1, Ann::Each(ab2)))
            } else {
                None
            }
        }
    }
}

/// `joinHtml` does not depend on the order.
pub proof fn lemma_join_comm(a: SHtml, b: SHtml)
    ensures join_html(a, b) == join_html(b, a),
{
}

/// The analysis of a partial's body (`partialOk`), with its annotations when it holds.
pub fn analyze_partial(p: &Policy, body: &Nodes) -> (r: Option<Vec<Ann>>)
    ensures
        (r is Some) == partial_ok(policy_view(*p), view_nodes(*body)),
        r is Some ==> ann_list_ok(policy_view(*p), SHtml::Data, view_nodes(*body), r->Some_0@, 0),
{
    match analyze_list(p, Html::Data, body) {
        Some((h, a)) => if is_data(&h) { Some(a) } else { None },
        None => None,
    }
}

// ---------------------------------------------------------------- exec: the checks of values

/// `strip_tnl`, lowercased.
fn lower_strip(s: &str) -> (r: Vec<char>)
    ensures r@ == lower_name(strip_tnl(s@)),
{
    let mut out: Vec<char> = Vec::with_capacity(s.len());
    let ghost mut read: Seq<char> = Seq::empty();
    let mut rest = s;
    proof { assert(out@ =~= lower_name(strip_tnl(read))); }
    loop
        invariant read + rest@ == s@, out@ == lower_name(strip_tnl(read)),
        decreases rest@.len(),
    {
        match split_first(rest) {
            None => {
                proof { assert(read + rest@ =~= read); }
                return out;
            }
            Some((c, after)) => {
                proof { assert(read.push(c).drop_last() =~= read); }
                if !(c == '\t' || c == '\n' || c == '\r') {
                    out.push(lower_exec(c));
                    proof { assert(out@ =~= lower_name(strip_tnl(read.push(c)))); }
                } else {
                    proof { assert(out@ =~= lower_name(strip_tnl(read.push(c)))); }
                }
                proof {
                    assert(read.push(c) + after@ =~= read + rest@);
                    read = read.push(c);
                }
                rest = after;
            }
        }
    }
}

/// `urlOk`.
pub fn url_ok_exec(p: &Policy, pre: Option<&Vec<char>>, s: &str) -> (r: bool)
    ensures
        r == url_ok(policy_view(*p), match pre {
            Some(q) => Some(q@),
            None => None,
        }, s@),
{
    let ghost spre = match pre {
        Some(q) => Some(q@),
        None => None::<Seq<char>>,
    };
    let v = lower_strip(s);
    let t: Vec<char> = match pre {
        Some(q) => {
            if q.len() == 0 {
                let mut i = 0;
                while i < v.len() && (v[i] as u32) <= 0x20
                    invariant 0 <= i <= v@.len(), lead_from(v@, 0) == lead_from(v@, i as int),
                    decreases v@.len() - i,
                {
                    i += 1;
                }
                chars_from(&v, i)
            } else {
                let mut t = copy_chars(q);
                let mut k = 0;
                while k < v.len()
                    invariant 0 <= k <= v@.len(), t@ == q@ + v@.subrange(0, k as int),
                    decreases v@.len() - k,
                {
                    t.push(v[k]);
                    proof { assert(t@ =~= q@ + v@.subrange(0, k as int + 1)); }
                    k += 1;
                }
                proof { assert(v@.subrange(0, v@.len() as int) =~= v@); }
                t
            }
        }
        None => v,
    };
    proof { assert(t@ == url_text(spre, s@)); }
    let mut k = 0;
    while k < t.len() && !(t[k] == ':' || is_url_term_exec(t[k]))
        invariant 0 <= k <= t@.len(), stop_from(t@, 0) == stop_from(t@, k as int),
        decreases t@.len() - k,
    {
        k += 1;
    }
    if k < t.len() && t[k] == ':' {
        match pre {
            Some(_) => {
                let mut sch: Vec<char> = Vec::new();
                let mut j = 0;
                while j < k
                    invariant 0 <= j <= k, k < t@.len(), sch@ == t@.subrange(0, j as int),
                    decreases k - j,
                {
                    sch.push(t[j]);
                    proof { assert(sch@ =~= t@.subrange(0, j as int + 1)); }
                    j += 1;
                }
                scheme_ok_exec(p, &sch)
            }
            None => false,
        }
    } else {
        true
    }
}

fn scheme_ok_exec(p: &Policy, sch: &Vec<char>) -> (r: bool)
    ensures r == scheme_ok(policy_view(*p), sch@),
{
    let n = sch.len();
    let js = eq_lit(sch, 0, n, &['j', 'a', 'v', 'a', 's', 'c', 'r', 'i', 'p', 't']);
    let vb = eq_lit(sch, 0, n, &['v', 'b', 's', 'c', 'r', 'i', 'p', 't']);
    proof {
        assert(sch@.subrange(0, n as int) =~= sch@);
    }
    !js && !vb && in_names_exec(&p.schemes, sch)
}

fn css_bad_exec(c: char) -> (r: bool)
    ensures r == css_bad(c),
{
    !(('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || ('0' <= c && c <= '9') || c == ' ' || c == '#' || c == '%'
        || c == '.' || c == ',' || c == '-' || c == '_')
}

/// `cssOk`.
pub fn css_ok_exec(s: &str) -> (r: bool)
    ensures r == css_ok(s@),
{
    let mut bad = false;
    let ghost mut read: Seq<char> = Seq::empty();
    let mut rest = s;
    loop
        invariant
            read + rest@ == s@,
            bad == any_css_bad(read),
        decreases rest@.len(),
    {
        match split_first(rest) {
            None => {
                proof { assert(read + rest@ =~= read); }
                return !bad;
            }
            Some((c, after)) => {
                proof {
                    if any_css_bad(read) {
                        let i = choose|i: int| 0 <= i < read.len() && css_bad(#[trigger] read[i]);
                        assert(read.push(c)[i] == read[i]);
                    }
                    if any_css_bad(read.push(c)) && !css_bad(c) {
                        let i = choose|i: int| 0 <= i < read.push(c).len() && css_bad(#[trigger] read.push(c)[i]);
                        assert(i < read.len());
                        assert(read[i] == read.push(c)[i]);
                    }
                    if css_bad(c) {
                        assert(read.push(c)[read.len() as int] == c);
                    }
                }
                bad = bad || css_bad_exec(c);
                proof {
                    assert(read.push(c) + after@ =~= read + rest@);
                    read = read.push(c);
                }
                rest = after;
            }
        }
    }
}

/// The check of an interpolation's string `s` (`check_ok`).
pub fn check_ok_exec(p: &Policy, c: &Check, s: &str) -> (r: bool)
    ensures r == check_ok(policy_view(*p), check_view(*c), s@),
{
    match c {
        Check::Forbid => false,
        Check::Plain => true,
        Check::Css => css_ok_exec(s),
        Check::UrlHead(q) => url_ok_exec(p, Some(q), s),
        Check::UrlAfter => url_ok_exec(p, None, s),
    }
}

} // verus!

// Dropping annotations does not recurse along a list (they are `Vec`s), only
// into blocks, as deep as the template nests them.

fn names(ns: &[&str]) -> Vec<Vec<char>> {
    ns.iter().map(|n| n.chars().collect()).collect()
}

impl Default for Policy {
    /// The fixed rules (spec 4.7.7), with nothing forbidden in addition.
    fn default() -> Policy {
        Policy {
            extra_attrs: Vec::new(),
            extra_prefixes: Vec::new(),
            allow_data: Vec::new(),
            forbidden_attrs: names(&["srcdoc", "to", "from", "values", "by"]),
            forbidden_prefixes: names(&["on"]),
            forbidden_elem_attrs: [("script", "src"), ("script", "href"), ("base", "href")]
                .iter()
                .map(|(e, a)| (e.chars().collect(), a.chars().collect()))
                .collect(),
            css_attrs: names(&["style"]),
            url_attrs: names(&[
                "action", "background", "cite", "classid", "codebase", "data", "dynsrc", "formaction",
                "href", "icon", "longdesc", "lowsrc", "manifest", "poster", "src",
            ]),
            url_parts: names(&["src", "uri", "url"]),
            schemes: names(&["http", "https", "mailto", "tel"]),
        }
    }
}
