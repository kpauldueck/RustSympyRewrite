"""Differential vectors for `sympy.discrete` (transforms, convolutions,
recurrences) and the primitive roots its number theoretic transform uses.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_discrete.py

Writes oracle/diff/core_discrete.json, replayed by
crates/rsympy-core/tests/diff_discrete.rs. An op is the function's
module path; it is called with the vector's positional arguments, through the
routes, so Python ints and SymPy numbers stay apart.
"""

import random

from sympy import (E, Float, I, Integer, Rational, S, Tuple, exp, pi, sqrt,
                   symbols)
from sympy.discrete import convolutions, recurrences, transforms
from sympy.ntheory import residue_ntheory

from exprenc import vector, write

u, v, w, x, y, z = symbols("u v w x y z")
rng = random.Random(14)
P = 3 * 2**8 + 1
BIG = 7 * 17 * 2**23 + 1

SEQUENCES = [
    [], [5], [x], (1, 2), (1, 2, 3), Tuple(1, x), [1, 2, 3, 4], [1, 2, 3],
    [True, 2], [S(3), 4], [Rational(1, 2), 3], [Rational(1, 2), S(3)],
    [Rational(5, 3), Rational(-7, 4), 0, 2, 1], [Float("1.5"), 2], [1.5, 2],
    [1 + 2 * I, 4 - 3 * I, S(5) / 4], [sqrt(2), 1, pi], [E, exp(I), 3],
    [x, y, z], [x + y, -x, x * y, 2, x**2], [0, 0, 0], [-1, 2, -3],
    ["x", "1/2"],
]
NO_SEQUENCES = [x, 5, S.Half, "ab", "", None, S.Zero, 0]
INTS = [[], [0], [0, 0], [1, 2, 3], [-4, 5], [0, -7, 0, 9], [10**20, -3, 7],
        [3, 0, 0], [-1, -1, -1, -1], [5]]


def main():
    out = []

    def add(fn, *args):
        module = fn.__module__
        out.append(vector(f"{module}.{fn.__name__}", args, fn))

    for seq in SEQUENCES + NO_SEQUENCES:
        for fn in (transforms.fft, transforms.ifft):
            add(fn, seq)
            add(fn, seq, 7)
        add(transforms.fwht, seq)
        add(transforms.ifwht, seq)
        for fn in (transforms.mobius_transform,
                   transforms.inverse_mobius_transform):
            add(fn, seq)
            add(fn, seq, False)
        for fn in (transforms.ntt, transforms.intt):
            add(fn, seq, P)
    add(transforms.fft, list(range(8)))
    add(transforms.fft, list(range(9)), 5)
    for fn in (transforms.ntt, transforms.intt):
        add(fn, [1, 2, 3], S(P))
        add(fn, [1, 2, 3], 15)
        add(fn, [1, 2, 3], 7)
        add(fn, [1, 2], 2)
        add(fn, [4], 2)
        add(fn, [1, 2], 3)
        add(fn, [1, 2], x)
        add(fn, [10**30, -5, S(7), True], P)
        add(fn, [rng.randrange(-BIG, BIG) for _ in range(20)], BIG)

    products = [convolutions.convolution_fwht, convolutions.convolution_subset,
                convolutions.covering_product,
                convolutions.intersecting_product]
    pairs = [(a, b) for a in SEQUENCES[:20] for b in SEQUENCES[:20]
             if rng.random() < 0.15]
    pairs += [([x, y], [z]), ([x, y, z], [u, v]), ((1, 2), (3, 4)), ((), [1]),
              ([], []), ((), ()), (x, [1]), ([1], x), (0, x), (S.Zero, x),
              (5, [1]), ("ab", [1]), ([1], "ab"), ("", [1]), (None, [1]),
              ([1, 2, 3], [])]
    for a, b in pairs:
        for fn in products:
            add(fn, a, b)
        add(convolutions.convolution_fft, a, b)
        add(convolutions.convolution_fft, a, b, 5)
        add(convolutions.convolution_ntt, a, b, P)
        add(convolutions.convolution, a, b)
        add(convolutions.convolution, a, b, 2)
        add(convolutions.convolution, a, b, 7, None, P)
        add(convolutions.convolution, a, b, 3, None, None, True)
        add(convolutions.convolution, a, b, 3, None, None, None, True)
    for a in INTS:
        for b in INTS:
            add(convolutions.convolution_int, a, b)
            add(convolutions.convolution_ntt, a, b, P)
            add(convolutions.convolution, a, b, 3, None, P)
            add(convolutions.convolution, a, b, 2)
    one = ([1, 2, 3], [4, 5])
    for extra in [(-1,), (S(2),), (2.0,), (x,), (0, 3, P), (0, 3, None, True),
                  (0, None, P, True), (0, None, None, True, True),
                  (0, None, P, False, False), (0, None, None, 0, 0),
                  (3, None, S(P)), (0, None, S(P)), (0, None, 15),
                  (3, 6), (0, 12)]:
        add(convolutions.convolution, *one, *extra)

    for c, b, n in [
            ([1, 1], [0, 1], 10), ([1, 1], [x, y], 10), ([x, y], [0, 1], 5),
            ([1, 2, 3, 0, 0, 4], [x, y, z], 16), ([], [], 3), ([], x, x),
            ([2], [3], 9), ([2], [x], 0), ([x], [1], 6), ([1, 1], [], 7),
            ([1, 1], [1, 2, 3], 7), ([1, 1], [1, 2], -1), ([1, 1], [1, 2], x),
            ([1, 1], [1, 2], S(8)), ([1, 1], [1, 2], 1.0), (x, [1], 2),
            ([1], x, 2), ((1, 1), (0, 1), 300), (0, [1], 2), (S.Zero, [1], 2),
            ([Rational(1, 2), -1, x], [1, S(2) / 3], 7), ([0, 0, 1], [1, 2, 3], 11),
            ([Float("0.5"), 1], [1, 1], 6), ([sqrt(2), 1], [1, 1], 6)]:
        add(recurrences.linrec, c, b, n)
    for c, n in [([1, 1], 0), ([1, 1], 1), ([1, 1], 2), ([x, y], 5),
                 ([3], 0), ([3], 1), ([3], 6), ([1, 2, 3], 25)]:
        add(recurrences.linrec_coeffs, [S(i) for i in c], n)

    for p in list(range(-1, 60)) + [
            2 * 49, 121, 2 * 121, 41, 47, 71, 191, 311, 409, 2 * 409,
            1681, 2 * 1681, 5**4, 2 * 3**5, 40487**2, 2 * 40487**2, 10**9 + 7,
            2 * (10**9 + 7), BIG, 2**89 - 1, 101 * 103]:
        add(residue_ntheory.primitive_root, p)
        add(residue_ntheory.primitive_root, p, False)
    for p in list(range(0, 28)) + [49, 98, 100]:
        for a in (1, 2, 3, 5, -1, p + 3):
            add(residue_ntheory.is_primitive_root, a, p)
    write("discrete", out, "sympy.discrete, and primitive roots")


if __name__ == "__main__":
    main()
