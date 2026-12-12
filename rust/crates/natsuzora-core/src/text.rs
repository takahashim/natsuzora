//! Text: HTML escaping (spec 4.4, `EscapeSpec`) and decimal integers
//! (`DecInt`).

use vstd::prelude::*;

verus! {

broadcast use vstd::seq::group_seq_lemmas;

// ---- HTML escaping ----

pub open spec fn escape_char_seq(c: char) -> Seq<char> {
    match c {
        '&' => seq!['&', 'a', 'm', 'p', ';'],
        '<' => seq!['&', 'l', 't', ';'],
        '>' => seq!['&', 'g', 't', ';'],
        '"' => seq!['&', 'q', 'u', 'o', 't', ';'],
        '\'' => seq!['&', '#', '3', '9', ';'],
        _ => seq![c],
    }
}

pub open spec fn escape_seq(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        escape_char_seq(s[0]) + escape_seq(s.subrange(1, s.len() as int))
    }
}

pub proof fn escape_seq_push(s: Seq<char>, c: char)
    ensures escape_seq(s.push(c)) == escape_seq(s) + escape_char_seq(c),
    decreases s.len(),
{
    if s.len() == 0 {
        reveal_with_fuel(escape_seq, 2);
        assert(s.push(c) =~= seq![c]);
    } else {
        let tail = s.subrange(1, s.len() as int);
        escape_seq_push(tail, c);
        reveal_with_fuel(escape_seq, 2);
        assert((s.push(c)).subrange(1, s.len() as int + 1) == tail.push(c));
        assert((s.push(c))[0] == s[0]);
    }
}

/// Append `input` to `out` with `&` `<` `>` `"` `'` escaped.
pub fn escape_into(out: &mut String, input: &str)
    ensures final(out)@ == old(out)@ + escape_seq(input@),
{
    let ghost prefix_seq = out@;
    let mut it = input.chars();
    let ghost mut idx: int = 0;
    let mut done = false;
    while !done
        invariant
            0 <= idx <= input@.len(),
            vstd::std_specs::iter::IteratorSpec::remaining(&it)
                == input@.subrange(idx, input@.len() as int),
            out@ == prefix_seq + escape_seq(input@.subrange(0, idx)),
            done ==> vstd::std_specs::iter::IteratorSpec::remaining(&it).len() == 0,
        decreases (input@.len() as int - idx) + (if done { 0int } else { 1int }),
    {
        let item = it.next();
        if let Some(c) = item {
            let ghost before = out@;
            if c == '&' {
                out.push('&'); out.push('a'); out.push('m'); out.push('p'); out.push(';');
            } else if c == '<' {
                out.push('&'); out.push('l'); out.push('t'); out.push(';');
            } else if c == '>' {
                out.push('&'); out.push('g'); out.push('t'); out.push(';');
            } else if c == '"' {
                out.push('&'); out.push('q'); out.push('u'); out.push('o'); out.push('t'); out.push(';');
            } else if c == '\'' {
                out.push('&'); out.push('#'); out.push('3'); out.push('9'); out.push(';');
            } else {
                out.push(c);
            }
            assert(out@ == before + escape_char_seq(c));
            proof {
                let prefix = input@.subrange(0, idx);
                assert(c == input@[idx]);
                assert(input@.subrange(0, idx + 1) == prefix.push(input@[idx]));
                escape_seq_push(prefix, input@[idx]);
                idx = idx + 1;
            }
        } else {
            done = true;
        }
    }
    assert(input@.subrange(0, idx) == input@);
}

// ---- Decimal integers ----

pub open spec fn digit_char(d: int) -> char {
    if d == 0 { '0' } else if d == 1 { '1' } else if d == 2 { '2' } else if d == 3 { '3' }
    else if d == 4 { '4' } else if d == 5 { '5' } else if d == 6 { '6' } else if d == 7 { '7' }
    else if d == 8 { '8' } else { '9' }
}

/// The decimal digits of a non-negative number, most significant first.
pub open spec fn dec_nat(n: nat) -> Seq<char>
    decreases n,
{
    if n < 10 {
        seq![digit_char(n as int)]
    } else {
        dec_nat((n / 10) as nat).push(digit_char((n % 10) as int))
    }
}

/// `DecInt`: a leading `-` for a negative number.
pub open spec fn dec_int(i: int) -> Seq<char> {
    if i >= 0 { dec_nat(i as nat) } else { seq!['-'] + dec_nat((-i) as nat) }
}

fn digit_exec(d: u64) -> (c: char)
    requires d < 10,
    ensures c == digit_char(d as int),
{
    if d == 0 { '0' } else if d == 1 { '1' } else if d == 2 { '2' } else if d == 3 { '3' }
    else if d == 4 { '4' } else if d == 5 { '5' } else if d == 6 { '6' } else if d == 7 { '7' }
    else if d == 8 { '8' } else { '9' }
}

fn push_dec_nat(out: &mut String, n: u64)
    ensures final(out)@ == old(out)@ + dec_nat(n as nat),
    decreases n,
{
    if n >= 10 {
        push_dec_nat(out, n / 10);
    }
    out.push(digit_exec(n % 10));
    proof {
        if n >= 10 {
            assert(dec_nat(n as nat) == dec_nat((n / 10) as nat).push(digit_char((n % 10) as int)));
        } else {
            assert(dec_nat(n as nat) == seq![digit_char(n as int)]);
            assert(old(out)@ + dec_nat(n as nat) == old(out)@.push(digit_char(n as int)));
        }
    }
}

/// Append the decimal form of `i` (`DecInt`).
pub fn push_dec_int(out: &mut String, i: i64)
    ensures final(out)@ == old(out)@ + dec_int(i as int),
{
    if i >= 0 {
        push_dec_nat(out, i as u64);
    } else {
        out.push('-');
        // |i| = -(i + 1) + 1 never overflows, even for i64::MIN.
        let m: u64 = ((-(i + 1)) as u64) + 1;
        push_dec_nat(out, m);
        proof {
            assert(out@ =~= old(out)@ + dec_int(i as int));
        }
    }
}


/// Escaping leaves a decimal integer unchanged: it has no special characters.
pub proof fn escape_dec_nat(n: nat)
    ensures escape_seq(dec_nat(n)) == dec_nat(n),
    decreases n,
{
    if n < 10 {
        reveal_with_fuel(dec_nat, 2);
        reveal_with_fuel(escape_seq, 2);
        assert(dec_nat(n) =~= seq![digit_char(n as int)]);
        assert(escape_seq(dec_nat(n)) =~= dec_nat(n));
    } else {
        escape_dec_nat((n / 10) as nat);
        reveal_with_fuel(dec_nat, 2);
        let d = digit_char((n % 10) as int);
        escape_seq_push(dec_nat((n / 10) as nat), d);
        assert(escape_char_seq(d) =~= seq![d]);
    }
}

pub proof fn escape_dec_int(i: int)
    ensures escape_seq(dec_int(i)) == dec_int(i),
{
    if i >= 0 {
        escape_dec_nat(i as nat);
    } else {
        escape_dec_nat((-i) as nat);
        // The result starts with `-`, which is not special; escape distributes over `+`.
        let tail = dec_nat((-i) as nat);
        reveal_with_fuel(escape_seq, 2);
        assert((seq!['-'] + tail).subrange(1, (seq!['-'] + tail).len() as int) =~= tail);
        assert(escape_seq(seq!['-'] + tail) =~= seq!['-'] + escape_seq(tail));
    }
}

} // verus!
