//! The rules of `_inverse_laplace_irrational`, from Bateman's tables.

/// One branch of the function. In the formulas `p0a` is SymPy's
/// `poles[0][a]` and `z0n` its `zeros[0][n]`.
pub(super) struct Rule {
    /// How many poles and zeros there are.
    pub counts: (usize, usize),
    /// Which exponents they have. The first rule with a true one decides.
    pub when: &'static str,
    pub defs: &'static [(&'static str, &'static str)],
    pub check: &'static str,
    /// More definitions, made after the check.
    pub then: &'static [(&'static str, &'static str)],
    pub result: &'static str,
}

pub(super) static RULES: &[Rule] = &[
    // 5.3.4
    Rule {
        counts: (1, 0),
        when: "p0n == -1 and p0m == S.Half",
        defs: &[("a_", "p0b / p0a"), ("k_", "1 / p0a * constants")],
        check: "a_.is_positive",
        then: &[],
        result: "k_ / sqrt(pi) / sqrt(t) - k_ * a_ * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t))",
    },
    // 5.3.10
    Rule {
        counts: (1, 0),
        when: "p0n == -2 and p0m == S.Half",
        defs: &[
            ("a_sq", "p0b / p0a"),
            ("a_", "a_sq ** 2"),
            ("k_", "1 / p0a ** 2 * constants"),
        ],
        check: "a_sq.is_positive",
        then: &[],
        result: "k_ * (1 - 2 / sqrt(pi) * sqrt(a_) * sqrt(t) + (1 - 2 * a_ * t) * exp(a_ * t) * (erf(sqrt(a_) * sqrt(t)) - 1))",
    },
    // 5.3.13
    Rule {
        counts: (1, 0),
        when: "p0n == -3 and p0m == S.Half",
        defs: &[("a_", "p0b / p0a"), ("k_", "1 / p0a ** 3 * constants")],
        check: "a_.is_positive",
        then: &[],
        result: "k_ * (2 / sqrt(pi) * (a_ ** 2 * t + 1) * sqrt(t) - a_ * t * exp(a_ ** 2 * t) * (2 * a_ ** 2 * t + 3) * erfc(a_ * sqrt(t)))",
    },
    // 5.3.16
    Rule {
        counts: (1, 0),
        when: "p0n == -4 and p0m == S.Half",
        defs: &[("a_", "p0b / p0a"), ("k_", "1 / p0a ** 4 * constants / 3")],
        check: "a_.is_positive",
        then: &[],
        result: "k_ * (t * (4 * a_ ** 4 * t ** 2 + 12 * a_ ** 2 * t + 3) * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 2 / sqrt(pi) * a_ ** 3 * t ** (S(5) / 2) * (2 * a_ ** 2 * t + 5))",
    },
    // 5.3.35/44
    Rule {
        counts: (1, 0),
        when: "p0n == -S.Half and p0m == 2",
        defs: &[
            ("a_", "sqrt(p0b / p0a)"),
            ("k_", "1 / sqrt(p0a) * constants"),
        ],
        check: "True",
        then: &[],
        result: "k_ * besselj(0, a_ * t)",
    },
    // 5.3.14
    Rule {
        counts: (1, 1),
        when: "p0n == -3 and p0m == S.Half and (z0n == S.Half) and (z0b == 0)",
        defs: &[("a_", "p0b"), ("k_", "sqrt(z0a) / p0a * constants")],
        check: "True",
        then: &[],
        result: "k_ * (2 * a_ ** 4 * t ** 2 + 5 * a_ ** 2 * t + 1) * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 2 / sqrt(pi) * a_ * (a_ ** 2 * t + 2) * sqrt(t)",
    },
    // 5.3.22
    Rule {
        counts: (1, 1),
        when: "p0n == -1 and p0m == 1 and (z0n == S.Half) and (z0m == 1)",
        defs: &[
            ("a_", "z0b / z0a"),
            ("b_", "p0b / p0a"),
            ("k_", "sqrt(z0a) / p0a * constants"),
        ],
        check: "True",
        then: &[],
        result: "k_ * (exp(-a_ * t) / sqrt(t) / sqrt(pi) + sqrt(a_ - b_) * exp(-b_ * t) * erf(sqrt(a_ - b_) * sqrt(t)))",
    },
    // 5.3.1
    Rule {
        counts: (2, 0),
        when: "p0n == -1 and p0m == 1 and (p1n == -S.Half) and (p1m == 1) and (p1b == 0)",
        defs: &[
            ("a_", "-p0b / p0a"),
            ("k_", "1 / sqrt(p1a) / p0a * constants"),
        ],
        check: "a_.is_positive",
        then: &[],
        result: "k_ / sqrt(a_) * exp(a_ * t) * erf(sqrt(a_) * sqrt(t))",
    },
    // 5.3.5
    Rule {
        counts: (2, 0),
        when: "p0n == -1 and p0m == 1 and (p0b == 0) and (p1n == -1) and (p1m == S.Half)",
        defs: &[
            ("a_", "p1b / p1a"),
            ("k_", "1 / p0a / p1a / a_ * constants"),
        ],
        check: "a_.is_positive",
        then: &[],
        result: "k_ * (1 - exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)))",
    },
    // 5.3.7
    Rule {
        counts: (2, 0),
        when: "p0n == -1 and p0m == S.Half and (p1n == -S.Half) and (p1m == 1) and (p1b == 0)",
        defs: &[
            ("a_", "p0b / p0a"),
            ("k_", "1 / (p0a * sqrt(p1a)) * constants"),
        ],
        check: "a_.is_positive",
        then: &[],
        result: "k_ * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t))",
    },
    // 5.3.8
    Rule {
        counts: (2, 0),
        when: "p0n == -S(3) / 2 and p0m == 1 and (p0b == 0) and (p1n == -1) and (p1m == S.Half)",
        defs: &[
            ("a_", "p1b / p1a"),
            ("k_", "1 / (p0a ** (S(3) / 2) * p1a) / a_ ** 2 * constants"),
        ],
        check: "a_.is_positive",
        then: &[],
        result: "k_ * (2 / sqrt(pi) * a_ * sqrt(t) + exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 1)",
    },
    // 5.3.11
    Rule {
        counts: (2, 0),
        when: "p0n == -2 and p0m == S.Half and (p1n == -1) and (p1m == 1) and (p1b == 0)",
        defs: &[
            ("a_sq", "p0b / p0a"),
            ("a_", "a_sq ** 2"),
            ("k_", "1 / p0a ** 2 / p1a * constants"),
        ],
        check: "a_sq.is_positive",
        then: &[],
        result: "k_ * (1 / a_ + (2 * t - 1 / a_) * exp(a_ * t) * erfc(sqrt(a_) * sqrt(t)) - 2 / sqrt(pi) / sqrt(a_) * sqrt(t))",
    },
    // 5.3.12
    Rule {
        counts: (2, 0),
        when: "p0n == -2 and p0m == S.Half and (p1n == -S.Half) and (p1m == 1) and (p1b == 0)",
        defs: &[
            ("a_", "p0b / p0a"),
            ("k_", "1 / p0a ** 2 / sqrt(p1a) * constants"),
        ],
        check: "a_.is_positive",
        then: &[],
        result: "k_ * (2 / sqrt(pi) * sqrt(t) - 2 * a_ * t * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)))",
    },
    // 5.3.15
    Rule {
        counts: (2, 0),
        when: "p0n == -3 and p0m == S.Half and (p1n == -S.Half) and (p1m == 1) and (p1b == 0)",
        defs: &[("a_", "p0b"), ("k_", "constants / sqrt(p1a) / p0a")],
        check: "True",
        then: &[],
        result: "k_ * ((2 * a_ ** 2 * t + 1) * t * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 2 / sqrt(pi) * a_ * t ** (S(3) / 2))",
    },
    // 5.3.23
    Rule {
        counts: (2, 0),
        when: "p0n == -1 and p0m == 1 and (p1n == -S.Half) and (p1m == 1)",
        defs: &[
            ("a_", "p0b / p0a"),
            ("b_", "p1b / p1a"),
            ("k_", "constants / sqrt(p1a) / p0a"),
        ],
        check: "True",
        then: &[],
        result: "k_ * (1 / sqrt(b_ - a_) * exp(-a_ * t) * erf(sqrt(b_ - a_) * sqrt(t)))",
    },
    // 5.3.6
    Rule {
        counts: (2, 1),
        when: "p0n == -1 and p0m == 1 and (p1n == -1) and (p1m == S.Half) and (z0n == S.Half) and (z0m == 1) and (z0b == 0)",
        defs: &[
            ("a_sq", "p1b / p1a"),
            ("a_", "a_sq ** 2"),
            ("b_", "-p0b / p0a"),
            ("k_", "sqrt(z0a) / p0a / p1a / (a_ - b_) * constants"),
        ],
        check: "a_sq.is_positive and b_.is_positive",
        then: &[],
        result: "k_ * (a_ * exp(a_ * t) * erfc(sqrt(a_) * sqrt(t)) + sqrt(a_) * sqrt(b_) * exp(b_ * t) * erfc(sqrt(b_) * sqrt(t)) - b_ * exp(b_ * t))",
    },
    // 5.3.17
    Rule {
        counts: (2, 1),
        when: "p0n == -1 and p0m == 1 and (p0b == 0) and (p1n == -1) and (p1m == S.Half) and (z0n == 1) and (z0m == S.Half)",
        defs: &[("a_num", "z0b / z0a"), ("a_", "p1b / p1a")],
        check: "a_ + a_num == 0",
        then: &[("k_", "z0a / p0a / p1a * constants")],
        result: "k_ * (2 * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 1)",
    },
    // 5.3.18
    Rule {
        counts: (2, 1),
        when: "p1n == -1 and p1m == 1 and (p1b == 0) and (p0n == -2) and (p0m == S.Half) and (z0n == 2) and (z0m == S.Half)",
        defs: &[("a_num", "z0b / z0a"), ("a_", "p0b / p0a")],
        check: "a_ + a_num == 0",
        then: &[("k_", "z0a ** 2 / p1a / p0a ** 2 * constants")],
        result: "k_ * (1 + 8 * a_ ** 2 * t * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 8 / sqrt(pi) * a_ * sqrt(t))",
    },
    // 5.3.19
    Rule {
        counts: (2, 1),
        when: "p1n == -1 and p1m == 1 and (p1b == 0) and (p0n == -3) and (p0m == S.Half) and (z0n == 3) and (z0m == S.Half)",
        defs: &[("a_num", "z0b / z0a"), ("a_", "p0b / p0a")],
        check: "a_ + a_num == 0",
        then: &[("k_", "z0a ** 3 / p1a / p0a ** 3 * constants")],
        result: "k_ * (2 * (8 * a_ ** 4 * t ** 2 + 8 * a_ ** 2 * t + 1) * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 8 / sqrt(pi) * a_ * sqrt(t) * (2 * a_ ** 2 * t + 1) - 1)",
    },
    // 5.3.2
    Rule {
        counts: (3, 0),
        when: "p0n == -1 and p0b == 0 and (p0m == 1) and (p1n == -1) and (p1m == 1) and (p2n == -S.Half) and (p2m == 1)",
        defs: &[
            ("a_", "-p1b / p1a"),
            ("k_", "1 / p0a / p1a / sqrt(p2a) * constants"),
        ],
        check: "a_.is_positive",
        then: &[],
        result: "k_ * (a_ ** (-S(3) / 2) * exp(a_ * t) * erf(sqrt(a_) * sqrt(t)) - 2 / a_ / sqrt(pi) * sqrt(t))",
    },
    // 5.3.9
    Rule {
        counts: (3, 0),
        when: "p0n == -1 and p0m == 1 and (p1n == -1) and (p1m == S.Half) and (p2n == -S.Half) and (p2m == 1) and (p2b == 0)",
        defs: &[
            ("a_sq", "p1b / p1a"),
            ("a_", "a_sq ** 2"),
            ("b_", "-p0b / p0a"),
            ("k_", "1 / p0a / p1a / sqrt(p2a) / (sqrt(b_) * (a_ - b_))"),
        ],
        check: "a_sq.is_positive and b_.is_positive",
        then: &[],
        result: "k_ * (sqrt(b_) * exp(a_ * t) * erfc(sqrt(a_) * sqrt(t)) + sqrt(a_) * exp(b_ * t) * erf(sqrt(b_) * sqrt(t)) - sqrt(b_) * exp(b_ * t))",
    },
];
