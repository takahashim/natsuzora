//! The arguments of an `include`: their names must be pairwise different
//! (spec 4.5). A tag with repeated names does not parse, and `include`
//! refuses them again when it binds the arguments; both rely on this one
//! predicate and this one check.

use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::vec::group_vec_axioms, vstd::seq::group_seq_lemmas};

/// No two arguments have the same name.
pub open spec fn keys_distinct<V>(args: Seq<(Seq<char>, V)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < args.len() ==> (#[trigger] args[a]).0 != (#[trigger] args[b]).0
}

/// An argument name, in either of the forms the code holds it.
pub trait Key {
    spec fn key(&self) -> Seq<char>;

    fn same(&self, other: &Self) -> (r: bool)
        ensures r == (self.key() == other.key());
}

impl Key for Vec<char> {
    open spec fn key(&self) -> Seq<char> {
        self@
    }

    fn same(&self, other: &Self) -> (r: bool) {
        if self.len() != other.len() {
            return false;
        }
        let mut k = 0;
        while k < self.len()
            invariant
                k <= self@.len(),
                self@.len() == other@.len(),
                forall|m: int| 0 <= m < k ==> self@[m] == other@[m],
            decreases self@.len() - k,
        {
            if self[k] != other[k] {
                proof { assert(self@ != other@); }
                return false;
            }
            k += 1;
        }
        proof { assert(self@ =~= other@); }
        true
    }
}

impl Key for String {
    open spec fn key(&self) -> Seq<char> {
        self@
    }

    fn same(&self, other: &Self) -> (r: bool) {
        self.as_str() == other.as_str()
    }
}

/// `keys_distinct`, for arguments whose names are `Key`s.
pub fn distinct_keys<K: Key, V>(args: &Vec<(K, V)>) -> (r: bool)
    ensures
        r == forall|a: int, b: int|
            0 <= a < b < args@.len() ==> (#[trigger] args@[a]).0.key() != (#[trigger] args@[b]).0.key(),
{
    let mut a = 0;
    while a < args.len()
        invariant
            a <= args@.len(),
            forall|x: int, y: int| 0 <= x < y < args@.len() && x < a
                ==> (#[trigger] args@[x]).0.key() != (#[trigger] args@[y]).0.key(),
        decreases args@.len() - a,
    {
        let mut b = a + 1;
        while b < args.len()
            invariant
                a < args@.len(),
                a + 1 <= b <= args@.len(),
                forall|x: int, y: int| 0 <= x < y < args@.len() && x < a
                    ==> (#[trigger] args@[x]).0.key() != (#[trigger] args@[y]).0.key(),
                forall|y: int| a < y < b ==> args@[a as int].0.key() != (#[trigger] args@[y]).0.key(),
            decreases args@.len() - b,
        {
            if args[a].0.same(&args[b].0) {
                return false;
            }
            b += 1;
        }
        a += 1;
    }
    true
}

} // verus!
