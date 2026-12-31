//! Python's `hash` of strings, bools and tuples of them, in the processes
//! that `PYTHONHASHSEED=0` starts: `And` and `Or` of `sympy.core.logic` sort
//! their arguments by it.

/// `hash(s)`: SipHash-1-3 with a zero key, for strings of ASCII characters.
pub(super) fn of_str(s: &str) -> i64 {
    let data = s.as_bytes();
    if data.is_empty() {
        return 0;
    }
    let mut v = [
        0x736f_6d65_7073_6575_u64,
        0x646f_7261_6e64_6f6d,
        0x6c79_6765_6e65_7261,
        0x7465_6462_7974_6573,
    ];
    let mut chunks = data.chunks_exact(8);
    for c in &mut chunks {
        let m = u64::from_le_bytes(c.try_into().expect("8 bytes"));
        v[3] ^= m;
        round(&mut v);
        v[0] ^= m;
    }
    let mut last = (data.len() as u64) << 56;
    for (i, b) in chunks.remainder().iter().enumerate() {
        last |= u64::from(*b) << (8 * i);
    }
    v[3] ^= last;
    round(&mut v);
    v[0] ^= last;
    v[2] ^= 0xff;
    for _ in 0..3 {
        round(&mut v);
    }
    no_minus_one((v[0] ^ v[1] ^ v[2] ^ v[3]) as i64)
}

fn round(v: &mut [u64; 4]) {
    v[0] = v[0].wrapping_add(v[1]);
    v[2] = v[2].wrapping_add(v[3]);
    v[1] = v[1].rotate_left(13) ^ v[0];
    v[3] = v[3].rotate_left(16) ^ v[2];
    v[0] = v[0].rotate_left(32);
    v[2] = v[2].wrapping_add(v[1]);
    v[0] = v[0].wrapping_add(v[3]);
    v[1] = v[1].rotate_left(17) ^ v[2];
    v[3] = v[3].rotate_left(21) ^ v[0];
    v[2] = v[2].rotate_left(32);
}

/// -1 means an error to CPython.
fn no_minus_one(h: i64) -> i64 {
    if h == -1 { -2 } else { h }
}

/// `hash(t)` of a tuple with these hashes of its items.
pub(super) fn of_tuple(items: &[i64]) -> i64 {
    const P1: u64 = 11_400_714_785_074_694_791;
    const P2: u64 = 14_029_467_366_897_019_727;
    const P5: u64 = 2_870_177_450_012_600_261;
    let mut acc = P5;
    for h in items {
        acc = acc.wrapping_add((*h as u64).wrapping_mul(P2));
        acc = acc.rotate_left(31).wrapping_mul(P1);
    }
    acc = acc.wrapping_add(items.len() as u64 ^ (P5 ^ 3_527_539));
    if acc == u64::MAX {
        return 1_546_275_796;
    }
    acc as i64
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::{of_str, of_tuple};

    pub(crate) fn like_cpython() {
        // PYTHONHASHSEED=0 python3.13 -c "print(hash('a'), ...)"
        for (s, h) in STRINGS {
            assert_eq!(of_str(s), *h, "{s}");
        }
        assert_eq!(of_tuple(&[of_str("Not"), of_str("a")]), NOT_A);
        assert_eq!(of_tuple(&[]), 5_740_354_900_026_072_187);
    }

    const STRINGS: &[(&str, i64)] = &[
        ("a", 4_644_417_185_603_328_019),
        ("extended_real", 3_145_121_427_268_037_767),
        ("12345678", 3_785_724_242_978_802_311),
        ("negative", 6_865_726_967_584_182_790),
        ("Not", -8_333_242_209_969_709_449),
    ];
    const NOT_A: i64 = 2_803_699_093_930_976_362;
}
