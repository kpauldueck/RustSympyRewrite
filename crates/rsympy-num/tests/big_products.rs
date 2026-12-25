//! Products of numbers of thousands of words, checked modulo two primes.
//!
//! dashu-int 0.6.2 lost a carry in three of these; 0.6.4 is right.

use rsympy_num::Int;

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 20
    }

    fn below(&mut self, n: usize) -> usize {
        self.next() as usize % n
    }

    /// A number of 4,000 to 13,000 words, in runs of equal and of random
    /// words, which make long carries.
    fn number(&mut self) -> Int {
        let words = 4_000 + self.below(9_000);
        let runs = 1 + self.below(6);
        let mut v = Vec::with_capacity(words);
        while v.len() < words {
            let kind = self.below(5);
            for _ in 0..1 + self.below(words / runs + 1) {
                v.push(match kind {
                    0 => 0,
                    1 => (self.next() << 30) ^ self.next(),
                    2 => 1 << 63,
                    _ => u64::MAX,
                });
            }
        }
        v.truncate(words);
        if v[words - 1] == 0 {
            v[words - 1] = u64::MAX;
        }
        let word = |n: Int, w: &u64| &(&n << 64) + &Int::from(*w);
        v.iter().rev().fold(Int::from(0u64), word)
    }
}

#[test]
fn products_are_right_modulo_primes() {
    let mut rng = Lcg(7);
    let primes = [(1u64 << 61) - 1, u64::MAX - 58].map(Int::from);
    let modulo = |n: &Int, p: &Int| n.py_mod(p).expect("p is not 0");
    let mut wrong = Vec::new();
    for i in 0..150 {
        let a = rng.number();
        let b = if i % 2 == 0 { a.clone() } else { rng.number() };
        let product = &a * &b;
        let right = |p| modulo(&product, p) == modulo(&(&modulo(&a, p) * &modulo(&b, p)), p);
        if !primes.iter().all(right) {
            wrong.push(i);
        }
    }
    assert!(wrong.is_empty(), "wrong products: {wrong:?}");
}
