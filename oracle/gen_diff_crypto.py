"""Differential vectors for `sympy.crypto.crypto`.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_crypto.py

Writes oracle/diff/core_crypto.json, replayed by
crates/rsympy-core/tests/diff_discrete.rs. An op is the function's name; it is
called with the vector's positional arguments (and the keyword arguments of a
last dict argument whose keys start with "="). exprenc has no encoding for
mutable matrices and elements of FF(p), so these travel as tuples:
("=Matrix", rows, cols, [entries]) and ("=FF", value, p).

Each vector starts from `sympy.core.random.seed(0)`, so the functions that
draw random numbers are tested for the numbers too, with and without a seed.
"""

import random
import warnings

from sympy import FF, Matrix
from sympy.crypto import crypto
from sympy.polys.domains.modularinteger import ModularInteger

from exprenc import vector, write

warnings.simplefilter("ignore")
rng = random.Random(7)

MESSAGES = ["", "ABC", "Hello, World!", "go navy beat army", "x", "  a  b\n",
            "ß ﬁ ı é 12", "GONAVYBEATARMY"]
ALPHABETS = [None, "", "ABC", "abcdefghijklmnopqrstuvwxyz ", "Helo, Wrd!",
             "AAB", ["AB", "CD"]]
PRIMES = [2, 3, 5, 7, 11, 19, 23, 43, 67, 103, 499, 10007, 1000003,
          2**61 - 1, 2**89 - 1]


def plain(v):
    """`v` with its matrices and field elements as tuples."""
    if isinstance(v, Matrix):
        return ("=Matrix", v.rows, v.cols, v.flat())
    if isinstance(v, ModularInteger):
        return ("=FF", int(v), v.modulus())
    if isinstance(v, (list, tuple)):
        return type(v)(plain(x) for x in v)
    return v


def main():
    out = []

    def add(name, *args, **kw):
        fn = getattr(crypto, name)
        recorded = args + (({"=" + k: v for k, v in kw.items()},) if kw else ())

        def run(*_):
            return plain(fn(*actual, **kw))
        actual = args
        out.append(vector(name, plain(recorded), run))

    for m in MESSAGES + [["ab", "C d"], [""], []]:
        add("AZ", m)
        for s in ALPHABETS:
            for key in (0, 1, 13, -5, 30):
                add("encipher_shift", m, key, s)
            add("decipher_shift", m, 3, s)
            add("encipher_rot13", m, s)
            add("decipher_rot13", m, s)
            for key in ((1, 0), (3, 16), (5, -2), (2, 1), (-7, 30), (25, 25)):
                add("encipher_affine", m, key, s)
                add("decipher_affine", m, key, s)
            add("encipher_atbash", m, s)
            add("decipher_atbash", m, s)
            for key in ("ABC", "", "lemon", "B", "?", ["a", "B"]):
                add("encipher_vigenere", m, key, s)
                add("decipher_vigenere", m, key, s)
            for join in (None, True, False):
                add("check_and_join", m, s, join)
    add("AZ")
    add("AZ", None)
    add("encipher_affine", "ABC", (1, 2, 3))
    for m in ("ABC", "hello", ""):
        for old, new in [("BAC", "ABC"), (None, "AB"), ("AB", None),
                         ("abc", "ab"), ("hh", "xy"), ("", ""), (None, None),
                         (None, "")]:
            add("encipher_substitution", m, old, new)
    for k in (-7, 0, 1, 3, 4, 9):
        for n in (-3, 0, 1, 4):
            add("cycle_list", k, n)
    for m in MESSAGES + ["hello world and all"]:
        for rails in (1, 2, 3, 4, 7, 50):
            add("encipher_railfence", m, rails)
            add("decipher_railfence", m, rails)
    add("encipher_railfence", "", 0)

    for key in ("", "b", "ab", "banana", "xyz", "aé"):
        for symbols in ("ab", "abn", "", "aab", "zyxzy"):
            add("padded_key", key, symbols)
    for m in MESSAGES:
        for key in ("", "gold bug", "AB", "JAZZ", "\u00e9A", "a1b2"):
            for name in ("bifid5", "bifid6"):
                add(f"encipher_{name}", m, key)
                add(f"decipher_{name}", m, key)
            for s in (None, "ABCD", "abcdefghijklmnopqrstuvwxy", "ABC", "AABB",
                      ["GOLD", "BUAC", "EFHI", "KNVY"], "x"):
                add("encipher_bifid", m, key, s)
                add("decipher_bifid", m, key, s)
    for key in ("abcde", "ab", "aab"):
        add("bifid_square", key)

    for m in MESSAGES + ["SMS now?", "a\u00e9 \u00e9 b", "tab\t", "$ & @"]:
        add("encode_morse", m)
        add("encode_morse", m, "`")
        add("encode_morse", m, "")
        add("encode_morse", m, "//")
        add("encode_morse", m, "A")
        add("encode_morse", m, "|", {"A": "x", "b": "", "n": "yy", "é": "z"})
        add("encode_morse", m, "A", {"A": "x"})
    for m in ("", "-.-|.|-.--", ".-||-...", "|.-||", "..--..|", "x", ".-`-.",
              ".-|||-.", "|", "||||", ".-//-.", ".-////-."):
        for sep in ("|", "`", "", "//"):
            add("decode_morse", m, sep)
        add("decode_morse", m, "|", {".-": "Q", "": "e"})
    add("decode_morse", "x|y", mapping={"x": "1", "y": "2"})

    rsa = [(2, 3, 1), (2, 3, 5), (5, 3, 15), (3, 5, 7), (2, 2, 3), (2, 2, 2, 3),
           (3, 3, 5), (2, 2, 2, 2, 3, 7), (61, 53, 17), (15, 7, 5), (1, 1, 2),
           (1, 5, 3), (4, 9, 5), (2, 7), (2, 1), (5,), (), (10007, 499, 5),
           (2**61 - 1, 2**89 - 1, 65537), (3, 5, 7, 11, 13), (3, 5, -7),
           (3, 5, 0)]
    for args in rsa:
        for kw in ({}, {"totient": "Carmichael"}, {"totient": "Euler"},
                   {"multipower": True}, {"totient": "x"}, {"index": 1},
                   {"totient": "Carmichael", "index": 2},
                   {"totient": "Carmichael", "index": -1},
                   {"totient": "Carmichael", "index": 1.5}, {"bad": 1},
                   {"public": True}):
            add("rsa_public_key", *args, **kw)
            add("rsa_private_key", *args, **kw)
    for i in (0, 2, 12, 100, -3, 10**30):
        for key in ((15, 7), (6, 1), (3233, 17), (15, -1), (0, 1), (-15, 7),
                    (105, 5), (1, 3), (15, 0), (36, 5)):
            for factors in (None, [], [3, 5], (3, 5, 7), [5, 3], [61, 53],
                            [4, 9], [6, 6], [15], [1, 15]):
                add("encipher_rsa", i, key, factors)
        add("decipher_rsa", i, (2773, 157), [47, 59])
    for a in [(1, 2, 1, 1), (3, 4, 5, 6), (5, 8, 6, 7), (1, 1, 2, 3),
              (0, 2, 3, 4), (-3, 5, 2, 2)]:
        add("kid_rsa_public_key", *a)
        add("kid_rsa_private_key", *a)
        add("encipher_kid_rsa", a[0], a[1:3])
        add("decipher_kid_rsa", 200, a[1:3])
    add("encipher_kid_rsa", 5, (0, 2))

    # seeds: none, a number, a sequence (long enough or not), another object
    seeds = [(), (None,), (0,), (3,), (-3,), (2**70,), ([5, 7, 1],), ((1, 9),),
             ([],), ("a",), (1.5,)]
    for seed in seeds:
        for digit in (1, 2, 5, 10, 31, 64, 90, 100):
            add("elgamal_private_key", digit, *seed)
            add("dh_private_key", digit, *seed)
        for i, key in [(3, (11, 2, 5)), (10, (1031, 14, 636)), (0, (2, 1, 1)),
                       (12, (11, 2, 5)), (-1, (11, 2, 5)), (1, (3, 2, 2)),
                       (10**20, (2**89 - 1, 3, 12345))]:
            add("encipher_elgamal", i, key, *seed)
        for i in (0, 1, 2, 45, 855, 10**20, -1):
            for key in ((6890, 11659), (3, 77), (5, 2), (2, 1), (2, 0)):
                add("encipher_gm", i, key, *seed)
            for key in (469, 77, 4, 3, 2, 1, 10403, (2**61 - 1) * 10007):
                add("encipher_bg", i, key, *seed)
        for p, q in [(3, 5), (131, 89), (499, 10007), (2**61 - 1, 1000003)]:
            add("gm_public_key", p, q, None, *(seed or (None,)))
    add("elgamal_private_key")
    add("dh_private_key")
    for key in ((1031, 14, 636), (11, 2, -3), (4, 2, -1), (0, 1, 1)):
        add("elgamal_public_key", key)
        add("dh_public_key", key)
        for b in (0, 1, 2, 7, 11, 12):
            add("dh_shared_key", key, b)
        for c in ((835, 271), (3, 5), (0, 1), (2, 2)):
            add("decipher_elgamal", c, key)

    for p in PRIMES + [1, 4, 15, 0, -7]:
        for q in (2, 7, 11, 13, 23, 10007, 9):
            add("gm_private_key", p, q)
            add("gm_public_key", p, q, 5)
            add("gm_public_key", p, q, 6)
            add("bg_private_key", p, q)
            add("bg_public_key", p, q)
    for p, q in [(3, 5), (131, 89), (67, 7), (2, 7), (7, 7), (1, 3), (19, 23),
                 (2**61 - 1, 7), (2**89 - 1, 3), (9, 3)]:
        for n in (0, 1, 2, 5, 12, 40, 700):
            m = [rng.randrange(p * q) for _ in range(n)]
            add("decipher_gm", m, (p, q))
            bits = [rng.randrange(2) for _ in range(n)]
            add("decipher_bg", (bits, rng.randrange(p * q)), (p, q))

    for L in ([1, 0, 1, 1, 0], [0, 1], [], 3):
        for P in (1, 2, 5):
            for k in (0, 1, 2, 5):
                add("lfsr_autocorrelation", L, P, k)
    add("lfsr_sequence", 1, [1], 1)
    add("lfsr_sequence", [1], 1, 1)

    # ----- matrices
    keys = [Matrix(2, 2, [1, 2, 3, 5]), Matrix(1, 1, [3]), Matrix(2, 2, [2, 0, 0, 2]),
            Matrix(3, 3, [17, 17, 5, 21, 18, 21, 2, 2, 19]),
            Matrix(2, 2, [-1, 30, 7, 4]), Matrix(1, 2, [1, 2]),
            Matrix(2, 2, [1, 1, 1, 1])]
    for key in keys:
        for m in MESSAGES + ["ABCD", "ABCDE"]:
            for s in ALPHABETS:
                add("encipher_hill", m, key, s)
                add("decipher_hill", m, key, s)
        for pad in ("Z", "z", "?", "", "ab"):
            add("encipher_hill", "ABCDE", key, None, pad)
            add("encipher_hill", "ABCDE", key, "ABCDEZ", pad)
    for key in ("", "ab", "gold bug", "abcd", "abc", "x", "Jazz9", ["ab", "cd"], None):
        if key is not None:
            add("bifid_square", key)
        if not isinstance(key, list):
            add("bifid5_square", key)
            add("bifid6_square", key)

    # ----- shift registers
    for p in (2, 3, 7):
        F = FF(p)
        for key, fill in [([1, 0, 0, 1], [1, 1, 0, 1]), ([1, 1], [0, 1]),
                          ([1], [1]), ([1, 2, 5], [1, 0]), ([1], [1, 1]),
                          ([], [1]), ([1], []), ([0, 1], [0, 0]),
                          ([1, 2, 3], [4, 5, 6])]:
            key = [F(x) for x in key]
            for n in (0, 1, 2, 10, 30, -1):
                add("lfsr_sequence", key, [F(x) for x in fill], n)
                add("lfsr_sequence", key, fill, n)
        for n in (1, 2, 3, 5, 8, 12, 20):
            for _ in range(6):
                add("lfsr_connection_polynomial",
                    [F(rng.randrange(p)) for _ in range(n)])
        add("lfsr_connection_polynomial", [F(0)] * 4)
        add("lfsr_connection_polynomial", [F(0)] * 3 + [F(1)])
        L = [F(rng.randrange(p)) for _ in range(12)]
        for P in (3, 7, 12, 13):
            for k in (0, 1, 3, 13):
                add("lfsr_autocorrelation", L, P, k)
    add("lfsr_connection_polynomial", [])
    add("lfsr_connection_polynomial", [1, 0])
    add("lfsr_sequence", [1], [1], 1)
    write("crypto", out, "sympy.crypto.crypto")


if __name__ == "__main__":
    main()
