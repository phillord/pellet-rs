//! The hash codes of Pellet's ATerms (aterm-java 1.8.2, Bob Jenkins' lookup2 over the structure
//! of the term).
//!
//! Pellet keeps the operands of `and` and `or` and the operands of an `EquivalentClasses` or
//! `DisjointClasses` axiom sorted by this code (`ATermUtils.toSet`, `Comparators.termComparator`,
//! a signed comparison), so the order in which the tableau tries disjuncts, and the side of an
//! equivalence that becomes the definition, follow from it. The codes are reproduced here to
//! take the same choices as Pellet (TASK-127). Only the shapes Pellet builds for concepts are
//! covered: a function applied to at most eleven arguments, an integer, a list. The unit tests
//! hold values printed by the library.

const GOLDEN: i32 = -1640531527;

/// Jenkins' mix of three words. Java's `>>` is arithmetic, as `i32`'s is.
fn mix(a: i32, b: i32, c: i32) -> (i32, i32, i32) {
    let (mut a, mut b, mut c) = (a, b, c);
    a = a.wrapping_sub(b).wrapping_sub(c) ^ (c >> 13);
    b = b.wrapping_sub(c).wrapping_sub(a) ^ a.wrapping_shl(8);
    c = c.wrapping_sub(a).wrapping_sub(b) ^ (b >> 13);
    a = a.wrapping_sub(b).wrapping_sub(c) ^ (c >> 12);
    b = b.wrapping_sub(c).wrapping_sub(a) ^ a.wrapping_shl(16);
    c = c.wrapping_sub(a).wrapping_sub(b) ^ (b >> 5);
    a = a.wrapping_sub(b).wrapping_sub(c) ^ (c >> 3);
    b = b.wrapping_sub(c).wrapping_sub(a) ^ a.wrapping_shl(10);
    c = c.wrapping_sub(a).wrapping_sub(b) ^ (b >> 15);
    (a, b, c)
}

/// Up to four words packed little end first, as the library packs characters and arguments.
fn pack(words: &[i32]) -> i32 {
    words.iter().enumerate().fold(0i32, |w, (i, &x)| {
        w.wrapping_add(x.wrapping_shl(8 * i as u32))
    })
}

/// The hash of the unquoted function symbol `name` of `arity` (`AFunImpl.hashFunction`).
pub fn afun(name: &str, arity: i32) -> i32 {
    let k: Vec<i32> = name.encode_utf16().map(i32::from).collect();
    let (mut a, mut b, mut c) = (GOLDEN, GOLDEN, arity + 1);
    let mut rest = &k[..];
    while rest.len() >= 12 {
        a = a.wrapping_add(pack(&rest[0..4]));
        b = b.wrapping_add(pack(&rest[4..8]));
        c = c.wrapping_add(pack(&rest[8..12]));
        (a, b, c) = mix(a, b, c);
        rest = &rest[12..];
    }
    c = c.wrapping_add(k.len() as i32);
    a = a.wrapping_add(pack(&rest[..rest.len().min(4)]));
    if rest.len() > 4 {
        b = b.wrapping_add(pack(&rest[4..rest.len().min(8)]));
    }
    if rest.len() > 8 {
        // The lowest byte of `c` holds the length.
        c = c.wrapping_add(pack(&rest[8..]).wrapping_shl(8));
    }
    mix(a, b, c).2
}

/// The hash of the empty list, a constant of the factory (`PureFactory`).
fn empty_list() -> i32 {
    240146486
}

/// The hash of `f(args)` for an unannotated application (`ATermApplImpl.hashFunction`).
pub fn appl(f: i32, args: &[i32]) -> i32 {
    debug_assert!(args.len() < 12);
    let (mut a, mut b, mut c) = (GOLDEN, GOLDEN, args.len() as i32);
    c = c.wrapping_add(empty_list().wrapping_shl(8));
    b = b.wrapping_add(f.wrapping_shl(8));
    a = a.wrapping_add(pack(&args[..args.len().min(4)]));
    if args.len() > 4 {
        b = b.wrapping_add(pack(&args[4..args.len().min(8)]));
    }
    if args.len() > 8 {
        c = c.wrapping_add(pack(&args[8..]).wrapping_shl(8));
    }
    mix(a, b, c).2
}

/// A name: a function of no arguments (`ATermUtils.makeTermAppl`).
pub fn name(s: &str) -> i32 {
    appl(afun(s, 0), &[])
}

/// An integer argument (`ATermIntImpl.hashFunction`).
pub fn int(v: i32) -> i32 {
    let a = GOLDEN
        .wrapping_add(empty_list().wrapping_shl(8))
        .wrapping_add(v);
    mix(a, GOLDEN, 2).2
}

/// A list whose elements have the hashes `items` (`ATermListImpl.hashFunction`, which folds from
/// the last element).
pub fn list(items: &[i32]) -> i32 {
    items.iter().rev().fold(empty_list(), |next, &first| {
        let a = GOLDEN
            .wrapping_add(empty_list().wrapping_shl(16))
            .wrapping_add(next.wrapping_shl(8))
            .wrapping_add(first);
        mix(a, GOLDEN, 3).2
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const NS: &str = "http://example.org/t#";

    fn n(s: &str) -> i32 {
        name(&format!("{NS}{s}"))
    }

    fn f(label: &str, arity: i32, args: &[i32]) -> i32 {
        appl(afun(label, arity), args)
    }

    #[test]
    fn names_of_every_length_match_the_library() {
        assert_eq!(name("abc"), -1116483057);
        assert_eq!(name("abcdefghijk"), -1907314555);
        assert_eq!(name("abcdefghijkl"), 218318761);
        assert_eq!(name("abcdefghijklmnopqrstuvwxyz0123"), -1958213110);
        assert_eq!(n("C0"), 2041777866);
        assert_eq!(n("C3"), -1504547801);
        assert_eq!(n("r0"), 58964151);
        assert_eq!(name("_TOP_"), 1965544614);
    }

    #[test]
    fn lists_integers_and_applications_match_the_library() {
        assert_eq!(empty_list(), 240146486);
        let (c0, c3, r0) = (n("C0"), n("C3"), n("r0"));
        assert_eq!(list(&[c0]), -483753207);
        assert_eq!(f("not", 1, &[c0]), -1499522991);
        assert_eq!(f("inv", 1, &[r0]), -454583909);
        assert_eq!(f("some", 2, &[r0, c3]), 1941075434);
        assert_eq!(f("all", 2, &[r0, c3]), -892779994);
        assert_eq!(f("min", 3, &[r0, int(3), c3]), -1094633402);
        assert_eq!(f("and", 1, &[list(&[c0, c3])]), 317500614);
        assert_eq!(f("or", 1, &[list(&[c0, c3])]), -1110084344);
        let not_c3 = f("not", 1, &[c3]);
        assert_eq!(f("and", 1, &[list(&[c0, c3, not_c3])]), 792912798);
    }
}
