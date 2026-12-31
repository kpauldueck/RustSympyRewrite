"""Vectors for ntheory, discrete, crypto, combinatorics and liealgebras.

Every vector is one call of a SymPy function or method on random arguments,
written with the texts of oracle/suite/codec.py: `f` is the function (or
`.method`), `a` the arguments, `k` those by keyword and `r` the result. With
`g` the first two arguments are a free group and relators, which stand for
their `FpGroup`. Before each call SymPy is in a fresh
state, and the arguments are read back from their texts, as Rust reads them.

By hand, for a throwaway comparison with other arguments:
    ... gen_diff_combi.py --seed 7 --times 10 --out /tmp/x.json
    RSYMPY_COMBI=/tmp/x.json cargo test -p rsympy-core --test all diff_combi::
"""

import argparse
import json
import pathlib
import random
import signal
import sys
import types
import warnings
from math import factorial as ifac

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "suite"))

import codec  # noqa: E402
import exprenc  # noqa: E402
from sympy import Integer, Rational, symbols  # noqa: E402
from sympy.combinatorics import (  # noqa: E402
    AlternatingGroup, CyclicGroup, DihedralGroup, Permutation,
    PermutationGroup, SymmetricGroup, AbelianGroup)
from sympy.combinatorics.fp_groups import FpGroup  # noqa: E402
from sympy.combinatorics.free_groups import free_group  # noqa: E402

NT = "sympy.ntheory."
CO = "sympy.combinatorics."
R = random.Random()


# the answers of these can depend on the order of a set of strings
HASH_ORDER = (".presentation", CO + "homomorphisms.group_isomorphism")

AUTOMATON = "rewritingsystem_fsm"


class TooSlow(BaseException):
    pass


class Out:
    def __init__(self, limit, stable, longest):
        self.stable, self.longest = stable, longest
        self.vectors, self.seen, self.limit = [], set(), limit
        self.left_out = {}

    def add(self, f, *args, **kw):
        """Records `f(*args)`, or `args[0].method(*args[1:])` for `.method`."""
        if self.stable and f in HASH_ORDER:
            return
        try:
            c = codec.Codec()
            group = isinstance(args[0], FpGroup) and self.stable
            if group:
                # (its state has parts in the order of a set)
                args = [args[0].free_group, args[0].relators, *args[1:]]
            texts = [c.text(a) for a in args]
            keywords = {k: c.text(v) for k, v in kw.items()}
        except codec.Unencodable as exc:
            self.left_out[f, str(exc)] = 1
            return
        assert f[0] == "." or callable(codec.resolve(f)), f
        key = json.dumps([f, group, texts, keywords])
        if key in self.seen:
            return
        self.seen.add(key)
        read = lambda t: codec.decode({"expr": t})  # noqa: E731
        codec.OBJECTS.clear()
        exprenc.fresh_state()
        args = [read(t) for t in texts]
        if group:
            args = [FpGroup(args[0], args[1]), *args[2:]]
        kw = {k: read(t) for k, t in keywords.items()}
        exprenc.fresh_state()
        v = {"f": f, "a": texts}
        if keywords:
            v["k"] = keywords
        if group:
            v["g"] = True
        signal.setitimer(signal.ITIMER_PROF, self.limit)
        try:
            func = getattr(args.pop(0), f[1:]) if f[0] == "." else codec.resolve(f)
            r = func(*args, **kw)
            if isinstance(r, types.GeneratorType) or type(r).__name__ in ("map", "filter", "array"):
                r = list(r)
            signal.setitimer(signal.ITIMER_PROF, 0)
            v["r"] = codec.Codec().text(r)
        except TooSlow:
            return
        except codec.Unencodable as exc:
            self.left_out[f, str(exc)] = 1
            return
        except Exception as exc:  # noqa: BLE001: the exception is the answer
            v["r"] = {"error": type(exc).__name__}
        finally:
            signal.setitimer(signal.ITIMER_PROF, 0)
        if self.stable and AUTOMATON in json.dumps(v):
            return
        if len(json.dumps(v)) < self.longest:
            self.vectors.append(v)


def expire(*_):
    raise TooSlow


def some_int(big=30):
    n = R.getrandbits(R.randint(1, R.choice([4, 8, 16, big])))
    return n if R.random() < 0.9 else -n


# ---------------------------------------------------------------------------

def ntheory(o):
    prime = lambda b=10: codec.resolve(NT + "generate.prevprime")(R.randint(5, 2**b))  # noqa: E731
    n, m = some_int(), some_int()
    p = prime(R.choice([4, 8, 12]))
    for f in ("generate._primepi", "generate.prevprime", "generate.composite", "generate.compositepi",
              "generate.prime", "generate.primorial"):
        o.add(NT + f, some_int(9))
    o.add(NT + "generate.primerange", abs(n) % 10**4, abs(n) % 10**4 + R.randint(-3, 90))
    o.add(NT + "generate.randprime", R.randint(2, 500), R.randint(300, 9000))
    for f in ("isprime", "is_mersenne_prime"):
        o.add(NT + "primetest." + f, some_int(90))
    o.add(NT + "primetest.is_euler_pseudoprime", abs(some_int(20)) | 1, R.randint(2, 30))
    o.add(NT + "primetest.is_extra_strong_lucas_prp", some_int(20))
    o.add(NT + "primetest.proth_test", some_int(16))
    for f in ("is_primitive_root", "n_order", "quadratic_residues", "is_quad_residue", "sqrt_mod",
              "discrete_log", "is_nthpow_residue", "nthroot_mod", "sqrt_mod_iter"):
        g = NT + "residue_ntheory." + f
        a, b = R.randint(-5, 400), R.choice([p, R.randint(1, 600)])
        if f == "quadratic_residues":
            o.add(g, b)
        elif f == "discrete_log":
            o.add(g, b, pow(R.randint(1, b + 1), R.randint(0, 50), b), R.randint(1, b + 1))
        elif f == "is_nthpow_residue":
            o.add(g, a, R.randint(0, 12), b)
        elif f == "nthroot_mod":
            k = R.randint(1, 12)
            o.add(g, pow(R.randint(1, 99), k, b), k, b, R.random() < 0.7)
        elif f == "sqrt_mod":
            o.add(g, R.choice([a, a*a]), b, R.random() < 0.6)
        elif f == "sqrt_mod_iter":
            o.add(g, a*a % b, b)
        else:
            o.add(g, a, b)
    o.add(NT + "residue_ntheory.primitive_root", R.choice([p, p*p, 2*p, abs(n) % 10**4]), R.random() < 0.6)
    o.add(NT + "residue_ntheory.quadratic_congruence", *(R.randint(-20, 60) for _ in "abc"), R.randint(1, 300))
    o.add(NT + "residue_ntheory._sqrt_mod_prime_power", R.randint(1, p), p, R.randint(1, 4))
    ms = [R.randint(1, 60) for _ in range(R.randint(1, 4))]
    us = [R.randint(-9, 90) for _ in ms]
    o.add(NT + "modular.crt", ms, us)
    o.add(NT + "modular.crt", [2, 3, 7, 11][:len(ms)], us, symmetric=True)
    o.add(NT + "modular.solve_congruence", *[(u, m) for u, m in zip(us, ms)])
    o.add(NT + "multinomial.binomial_coefficients_list", R.randint(0, 14))
    o.add(NT + "multinomial.binomial_coefficients", R.randint(0, 9))
    o.add(NT + "multinomial.multinomial_coefficients", R.randint(0, 5), R.randint(0, 6))
    o.add(NT + "digits.digits", some_int(60), R.randint(-9, 40), R.choice([None, 3, 40]))
    o.add(NT + "digits.count_digits", some_int(60), R.randint(2, 40))
    o.add(NT + "digits.is_palindromic", some_int(16), R.randint(2, 20))
    q = Rational(R.randint(1, 60), R.randint(1, 80))
    o.add(NT + "egyptian_fraction.egyptian_fraction", q,
          R.choice(["Greedy", "Graham Jewett", "Takenouchi", "Golomb"]))
    o.add(NT + "continued_fraction.continued_fraction_periodic",
          R.randint(-30, 30), R.randint(1, 30), R.choice([0, 2, 3, 5, 7, 13, 94, 12]), R.randint(1, 4))
    o.add(NT + "continued_fraction.continued_fraction", R.choice(
        [q, Integer(n), codec.resolve("sympy.sqrt")(R.randint(1, 90))*R.choice([1, q]) + R.choice([0, q])]))
    cf = [R.randint(1, 9) for _ in range(R.randint(0, 6))]
    o.add(NT + "continued_fraction.continued_fraction_reduce",
          cf + R.choice([[], [[R.randint(1, 9) for _ in range(R.randint(1, 3))]]]))
    o.add(NT + "continued_fraction.continued_fraction_convergents", cf)
    o.add(NT + "partitions_._partition", some_int(9))
    o.add(NT + "bbp_pi.pi_hex_digits", R.randint(-1, 300), R.randint(-1, 20))
    for f in ("factorint", "divisors", "proper_divisors", "divisor_count", "antidivisors", "antidivisor_count",
              "udivisors", "udivisor_count", "is_perfect", "is_abundant", "is_deficient", "is_carmichael",
              "is_amicable", "drm", "dra", "multiplicity", "perfect_power", "core", "primefactors",
              "smoothness", "smoothness_p", "abundance", "mersenne_prime_exponent", "pollard_rho", "pollard_pm1",
              "factorrat", "find_carmichael_numbers_in_range", "find_first_n_carmichaels",
              "multiplicity_in_factorial", "proper_divisor_count", "udivisor_count"):
        g = NT + "factor_." + f
        if f in ("is_amicable",):
            o.add(g, *R.choice([(220, 284), (n, m), (1184, 1210)]))
        elif f in ("drm", "dra"):
            o.add(g, some_int(), R.randint(2, 16))
        elif f in ("multiplicity", "multiplicity_in_factorial"):
            o.add(g, R.randint(1, 12), some_int(40))
        elif f == "core":
            o.add(g, some_int(), R.randint(2, 4))
        elif f == "factorrat":
            o.add(g, q)
        elif f == "find_carmichael_numbers_in_range":
            o.add(g, R.randint(0, 900), R.randint(500, 1800))
        elif f == "mersenne_prime_exponent":
            o.add(g, R.randint(-1, 20))
        elif f == "find_first_n_carmichaels":
            o.add(g, R.randint(0, 3))
        else:
            o.add(g, some_int(R.choice([12, 30, 44])))
    o.add(NT + "ecm.ecm", prime(24)*prime(26), 1000, 20000, 100, R.randint(1, 999))
    o.add(NT + "qs.qs_factor", prime(24)*prime(26), 300, 3000, 50, R.randint(1, 999))


def discrete(o):
    nums = lambda k, big=9: [R.choice([1, 1, Integer(1)])*R.randint(-big, big) for _ in range(k)]  # noqa: E731
    D = "sympy.discrete."
    a, b = nums(R.randint(0, 6)), nums(R.randint(1, 6))
    for f in ("convolution_fwht", "convolution_subset", "covering_product", "intersecting_product"):
        o.add(D + "convolutions." + f, a, b)
    o.add(D + "convolutions.convolution_ntt", a, b, 7*17*2**23 + 1 if R.random() < 0.7 else 19*2**10 + 1)
    o.add(D + "convolutions.convolution", a, b, **R.choice(
        [{}, {"cycle": R.randint(0, 8)}, {"dyadic": True}, {"prime": 19*2**10 + 1}, {"subset": True},
         {"dyadic": True, "cycle": R.randint(1, 5)}]))
    o.add(D + "convolutions.convolution_fft", a, b)
    for f in ("fwht", "ifwht", "mobius_transform", "inverse_mobius_transform"):
        o.add(D + "transforms." + f, a)
    o.add(D + "transforms.ntt", a, 19*2**10 + 1)
    o.add(D + "transforms.intt", a, 19*2**10 + 1)
    o.add(D + "transforms.fft", a[:4])
    k = R.randint(1, 4)
    o.add(D + "recurrences.linrec", nums(k), nums(R.randint(0, k)), R.randint(0, 40))
    o.add(D + "recurrences.linrec_coeffs", nums(k), R.randint(0, 20))


def crypto(o):
    C = "sympy.crypto.crypto."
    letters = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    word = lambda n: "".join(R.choice(letters) for _ in range(n))  # noqa: E731
    msg = R.choice([word(R.randint(0, 14)), "Meet me on Monday", "go navy! beat army!"])
    k = R.randint(-30, 60)
    o.add(C + "encipher_shift", msg, k)
    o.add(C + "decipher_shift", msg, k)
    o.add(C + "encipher_rot13", msg)
    o.add(C + "encipher_affine", msg, (R.randint(1, 26), k))
    o.add(C + "decipher_affine", msg, (R.randint(1, 26), k))
    o.add(C + "encipher_atbash", msg)
    o.add(C + "encipher_substitution", msg, word(3), word(3))
    key = word(R.randint(1, 6))
    for f in ("vigenere", "bifid5", "bifid6"):
        o.add(C + "encipher_" + f, msg, key)
        o.add(C + "decipher_" + f, msg, key)
    o.add(C + "encipher_railfence", msg, R.randint(1, 5))
    o.add(C + "decipher_railfence", msg, R.randint(1, 5))
    o.add(C + "encode_morse", msg)
    o.add(C + "decode_morse", R.choice([".-|-...||-.-.", "--|.|.|-||--|.", ".-.-.-|"]))
    primes = [2, 3, 5, 7, 11, 13, 17, 23, 29, 101, 103, 107]
    p, q, r = (R.choice(primes) for _ in "pqr")
    e = R.randint(1, 40)
    for f in ("rsa_public_key", "rsa_private_key"):
        o.add(C + f, p, q, e)
        o.add(C + f, p, q, r, e, totient=R.choice(["Euler", "Carmichael"]))
        o.add(C + f, p, q, e, index=R.choice([0, 1, 2]), multipower=True)
    o.add(C + "encipher_rsa", R.randint(0, 100), (p*q, e))
    o.add(C + "decipher_rsa", R.randint(0, 100), (p*q, e))
    o.add(C + "kid_rsa_public_key", *(R.randint(1, 9) for _ in "abAB"))
    o.add(C + "kid_rsa_private_key", *(R.randint(1, 9) for _ in "abAB"))
    o.add(C + "elgamal_private_key", R.randint(3, 10))
    o.add(C + "elgamal_public_key", (R.choice(primes[3:]), R.randint(2, 6), R.randint(2, 40)))
    o.add(C + "encipher_elgamal", R.randint(0, 100), (101, 2, R.randint(1, 90)))
    o.add(C + "decipher_elgamal", (R.randint(1, 100), R.randint(1, 100)), (101, 2, R.randint(1, 90)))
    o.add(C + "dh_private_key", R.randint(3, 10))
    o.add(C + "dh_public_key", (101, 2, R.randint(1, 90)))
    o.add(C + "dh_shared_key", (101, 2, R.randint(1, 90)), R.randint(1, 90))
    o.add(C + "gm_private_key", p, q)
    o.add(C + "gm_public_key", p, q)
    o.add(C + "encipher_gm", R.randint(0, 30), (77, 6))
    o.add(C + "bg_private_key", p, q)
    o.add(C + "bg_public_key", p, q)
    o.add(C + "encipher_bg", R.randint(0, 30), 77)
    o.add(C + "padded_key", key, letters)
    o.add(C + "check_and_join", msg, letters)
    o.add(C + "cycle_list", k, 26)


def perm(n):
    p = list(range(n))
    R.shuffle(p)
    return Permutation(p)


def permutations(o):
    n = R.randint(1, 7)
    a, b = perm(n), perm(R.choice([n, n, R.randint(1, 7)]))
    for f in ("rank", "rank_nonlex", "rank_trotterjohnson", "order", "parity", "inversions", "descents",
              "ascents", "min", "max", "length", "index", "runs", "inversion_vector",
              "next_lex", "next_nonlex", "next_trotterjohnson", "list", "support", "signature", "transpositions",
              "atoms", "commutes_with", "commutator",
              "get_precedence_distance", "get_adjacency_distance", "get_positional_distance", "mul_inv", "resize"):
        if f == "mul_inv":
            o.add("." + f, a, perm(n))
        elif f in ("commutes_with", "commutator") or f.endswith("distance"):
            o.add("." + f, a, b)
        elif f == "resize":
            o.add("." + f, a, R.randint(0, 9))
        elif f == "list":
            o.add("." + f, a, R.choice([None, R.randint(0, 9)]))
        else:
            o.add("." + f, a)
    for f in ("__mul__", "__xor__", "__call__", "__eq__"):
        o.add("." + f, a, b if f != "__call__" else R.randint(0, n))
    for f in ("__pow__", "__add__", "__sub__"):
        o.add("." + f, a, R.randint(-9, 30))
    P = CO + "permutations.Permutation."
    o.add(P + "unrank_lex", n, R.randint(0, 5040))
    o.add(P + "unrank_nonlex", n, R.randint(0, 5040))
    o.add(P + "unrank_trotterjohnson", n, R.randrange(ifac(n)))
    o.add(P + "from_sequence", [R.randint(0, 9) for _ in range(n)])
    o.add(P + "from_inversion_vector", [R.randint(0, 2) for _ in range(n)])
    o.add(P + "josephus", R.randint(1, 5), R.randint(1, 9), R.randint(1, 3))
    o.add(P + "random", n)
    o.add(P[:-1], [R.sample(range(9), R.randint(1, 4)) for _ in range(R.randint(0, 3))])
    o.add(P[:-1], [R.randint(0, 4) for _ in range(R.randint(0, 5))])


def group():
    k = R.random()
    if k < 0.5:
        n = R.randint(2, 7)
        return PermutationGroup([perm(n) for _ in range(R.randint(1, 3))])
    n = R.randint(1, 7)
    return R.choice([SymmetricGroup, AlternatingGroup, CyclicGroup, DihedralGroup])(n) if k < 0.9 else \
        AbelianGroup(*(R.randint(2, 4) for _ in range(R.randint(1, 3))))


def member(g):
    return g.random() if g.order() > 1 else g.identity


PLAIN = ("order abelian_invariants center derived_series derived_subgroup is_transitive is_abelian "
         "is_solvable is_nilpotent is_primitive is_alt_sym is_cyclic is_perfect lower_central_series "
         "composition_series orbits transitivity_degree max_div is_dihedral is_symmetric "
         "is_alternating is_polycyclic strong_gens base basic_stabilizers "
         "random schreier_sims_incremental sylow minimal_blocks schreier_sims_random "
         "polycyclic_group strong_presentation presentation baseswap").split()


def groups(o):
    g = group()
    n = g.degree
    p = perm(n)
    order = g.order()
    for f in PLAIN:
        if f == "sylow":
            o.add(".sylow_subgroup", g, R.choice([2, 3, 5]))
        elif f == "is_primitive":
            o.add("." + f, g, R.random() < 0.5)
        elif f == "random":
            o.add("." + f, g)
        elif f in ("presentation", "strong_presentation"):
            if order < 60:
                o.add("." + f, g)
        elif isinstance(getattr(type(g), f, None), property):
            o.add(".__getattribute__", g, f)
        else:
            o.add("." + f, g)
    o.add(".contains", g, p)
    o.add(".contains", g, p, False)
    o.add(".coset_factor", g, p, R.random() < 0.5)
    o.add(".generator_product", g, member(g), R.random() < 0.5)
    o.add(".coset_rank", g, p)
    o.add(".coset_unrank", g, R.randint(-1, order))
    o.add(".orbit", g, R.randint(0, n - 1))
    o.add(".orbit_rep", g, R.randint(0, n - 1), R.randint(0, n - 1))
    o.add(".orbit_transversal", g, R.randint(0, n - 1), R.random() < 0.5)
    o.add(".schreier_vector", g, R.randint(0, n - 1))
    o.add(".stabilizer", g, R.randint(0, n - 1))
    o.add(".pointwise_stabilizer", g, [R.randint(0, n - 1), R.randint(0, n - 1)])
    o.add(".make_perm", g, R.randint(1, 6))
    o.add(".minimal_block", g, R.sample(range(n), 2) if n > 1 else [0, 0])
    h = group()
    o.add(".is_subgroup", h, g)
    o.add(".is_subgroup", h, g, 0)
    o.add(".__mul__", g, h)
    o.add(".equals", g, h)
    o.add(".__eq__", g, h)
    if h.degree == n:
        o.add(".centralizer", g, h)
        o.add(".normal_closure", g, h)
        o.add(".commutator", g, g, h)
        o.add(".is_normal", h, g)
    if order <= 120:
        o.add(".coset_table", g, PermutationGroup([member(g)]))
        o.add(".coset_transversal", g, PermutationGroup([member(g)]))


def small(o):
    n = R.randint(1, 7)
    parts = []
    while sum(parts) < n:
        parts.append(R.randint(1, n - sum(parts)))
    ip = codec.resolve(CO + "partitions.IntegerPartition")(parts)
    for f in ("prev_lex", "next_lex", "as_dict", "as_ferrers"):
        o.add("." + f, ip)
    o.add(".__getattribute__", ip, "conjugate")
    o.add(CO + "partitions.random_integer_partition", R.randint(0, 20))
    P = CO + "partitions."
    for f, k in (("RGS_unrank", 2), ("RGS_enum", 1)):
        o.add(P + f, *(R.randint(0, 9) for _ in range(k)))
    rgs = [0]
    for _ in range(n - 1):
        rgs.append(R.randint(0, max(rgs) + 1))
    o.add(P + "RGS_rank", rgs)
    o.add(P + "Partition.from_rgs", rgs, list(range(n)))
    part = codec.resolve(P + "Partition").from_rgs(rgs, list(range(n)))
    for f in ("partition", "rank", "RGS"):
        o.add(".__getattribute__", part, f)
    o.add(".__add__", part, R.randint(-5, 20))
    o.add(".sort_key", part)
    F = CO + "prufer.Prufer"
    code = [R.randint(0, n + 1) for _ in range(n)]
    pr = codec.resolve(F)(code)
    for f in ("tree_repr", "prufer_repr", "rank", "nodes", "size"):
        o.add(".__getattribute__", pr, f)
    o.add(".next", pr, R.randint(1, 9))
    o.add(".prev", pr, R.randint(1, 9))
    o.add(F + ".unrank", R.randint(0, 200), R.randint(2, 7))
    o.add(F + ".to_tree", code)
    o.add(F + ".edges", *[R.sample(range(5), R.randint(2, 4)) for _ in range(2)])
    S = CO + "subsets.Subset"
    base = list("abcdef")[:R.randint(1, 6)]
    sub = R.sample(base, R.randint(0, len(base)))
    s = codec.resolve(S)(sub, base)
    for f in ("rank_binary", "rank_lexicographic", "rank_gray", "size", "cardinality", "superset_size"):
        o.add(".__getattribute__", s, f)
    for f in ("next_binary", "prev_binary", "next_lexicographic", "prev_lexicographic", "next_gray", "prev_gray"):
        o.add("." + f, s)
    o.add(S + ".unrank_binary", R.randint(0, 70), base)
    o.add(S + ".unrank_gray", R.randint(0, 70), base)
    o.add(S + ".subset_indices", sub, base)
    o.add(S + ".bitlist_from_subset", sub, base)
    G = CO + "graycode."
    bits = "".join(R.choice("01") for _ in range(n))
    o.add(G + "gray_to_bin", bits)
    o.add(G + "bin_to_gray", bits)
    o.add(G + "graycode_subsets", base[:4])
    o.add(G + "get_subset_from_bitstring", base, "".join(R.choice("01") for _ in base))
    o.add(G + "random_bitstring", n)
    o.add(G + "GrayCode.unrank", n, R.randint(0, 140))
    T = CO + "tensor_can."
    k = R.randint(1, 3)
    o.add(T + "get_symmetric_group_sgs", R.randint(1, 5), R.random() < 0.5)
    base_, gens = codec.resolve(T + "get_symmetric_group_sgs")(2, R.random() < 0.5)
    g = list(range(2*k))
    R.shuffle(g)
    g = Permutation([*g, 2*k, 2*k + 1])
    free = R.randint(0, k)
    o.add(T + "canonicalize", g, list(range(2*free, 2*k)) if free else list(range(2*k)),
          R.choice([0, 1, None]), (base_, gens, k, R.choice([0, 1])))
    o.add(CO + "group_numbers.is_nilpotent_number", R.randint(1, 900))
    o.add(CO + "group_numbers.is_abelian_number", R.randint(1, 900))
    o.add(CO + "group_numbers.is_cyclic_number", R.randint(1, 900))
    o.add(CO + "group_numbers.groups_count", R.randint(1, 1100))
    o.add(CO + "schur_number.schur_partition", R.randint(1, 30))


def words(o):
    k = R.randint(1, 3)
    F = free_group(symbols("x:%d" % k))[0]
    gens = F.generators

    def word(n=5):
        w = F.identity
        for _ in range(R.randint(0, n)):
            w *= R.choice(gens)**R.randint(-3, 3)
        return w

    a, b, c = word(), word(), word(2)
    for f in ("__mul__", "__truediv__", "__add__", "commutator", "__lt__", "__le__", "__gt__", "__ge__", "__eq__",
              "is_dependent", "is_independent", "is_cyclic_conjugate", "power_of"):
        o.add("." + f, a, R.choice([b, a, c]))
    for f in ("inverse", "is_cyclically_reduced",
              "identity_cyclic_reduction", "order"):
        o.add("." + f, a)
    o.add(".cyclic_reduction", a, R.random() < 0.5)
    for f in ("array_form", "letter_form", "letter_form_elm", "ext_rep", "is_identity"):
        o.add(".__getattribute__", a, f)
    o.add(".__pow__", a, R.randint(-4, 5))
    o.add("builtins.str", a)
    o.add("builtins.len", a)
    i, j = R.randint(-1, 9), R.randint(0, 12)
    o.add(".subword", a, i, j)
    o.add(".subword", a, i, j, False)
    o.add(".substituted_word", a, i, j, b)
    o.add(".cyclic_subword", a, i, R.randint(0, 6))
    o.add(".subword_index", a, c)
    o.add(".eliminate_word", a, R.choice(gens), b, inverse=R.random() < 0.5)
    o.add(".eliminate_word", a, c, b)
    o.add(".exponent_sum", a, R.choice(gens))
    o.add(".generator_count", a, R.choice(gens))
    o.add(".sub_syllables", a, R.randint(0, 3), R.randint(0, 6))
    o.add(".number_syllables", a)


RELATORS = [
    lambda x, y: [x**2, y**3, (x*y)**R.randint(2, 5)],
    lambda x, y: [x**R.randint(2, 5), y**2, (x*y)**2],
    lambda x, y: [x**R.randint(2, 4), y**R.randint(2, 4), x*y*x**-1*y**-1],
    lambda x, y: [x**4, x**2*y**-2, y**-1*x*y*x],
    lambda x, y: [x**3, y**3, (x*y)**2],
    lambda x, y: [x*y**-1*x**2*y, y**R.randint(2, 3)*x],
]


def presentations(o):
    F, x, y = free_group("x, y")
    rels = R.choice(RELATORS)(x, y)
    G = FpGroup(F, rels)
    o.add(CO + "fp_groups.FpGroup", F, rels)
    for f in (".order", ".random", "builtins.str"):
        o.add(f, G)
    sub = R.choice([[x], [y], [x*y], [x**2]])
    o.add(".coset_enumeration", G, sub, R.choice(["relator_based", "coset_table_based"]))
    o.add(".coset_table", G, sub)
    o.add(".index", G, sub)
    o.add(".subgroup", G, sub)
    w = R.choice([x*y*x, x**2*y**-1, y*x**-1*y**2, x*y])
    o.add(".reduce", G, w)
    o.add(".equals", G, w, R.choice([x, y**-1, x*y, w*rels[0]]))
    o.add(".make_confluent", G)
    o.add(CO + "fp_groups.low_index_subgroups", G, R.randint(1, 4))
    o.add(CO + "fp_groups.simplify_presentation", G)
    o.add(CO + "fp_groups.reidemeister_presentation", G, sub)
    o.add(CO + "coset_table.modified_coset_enumeration_r", G, sub)
    o.add(CO + "coset_table.coset_enumeration_c", G, sub)
    for f in ("is_abelian", "is_nilpotent", "is_solvable", "is_cyclic", "abelian_invariants",
              "derived_series") + (() if o.stable else ("elements", "center")):
        o.add(".__getattribute__" if isinstance(getattr(FpGroup, f, None), property) else "." + f, G,
              *([f] if isinstance(getattr(FpGroup, f, None), property) else []))
    n = R.randint(3, 4)
    D = DihedralGroup(n)
    F2, r, s = free_group("r, s")
    P = FpGroup(F2, [r**n, s**2, (r*s)**2])
    H = CO + "homomorphisms."
    o.add(H + "homomorphism", P, D, [r, s], D.generators)
    o.add(H + "homomorphism", D, D, D.generators, [member(D), member(D)])
    o.add(H + "homomorphism", P, D, [r, s], [member(D), member(D)])
    o.add(H + "group_isomorphism", D, R.choice([P, D, CyclicGroup(2*n)]))
    o.add(H + "is_isomorphic", D, R.choice([P, CyclicGroup(2*n), SymmetricGroup(3)]))
    pc = group()
    o.add(".polycyclic_group", pc)
    try:
        c = pc.polycyclic_group().collector
        gens = c.free_group.generators
    except Exception:  # noqa: BLE001: SymPy fails for some of them
        return
    if gens:
        g = member(pc)
        o.add(".exponent_vector", c, g)
        o.add(".depth", c, g)
        o.add(".leading_exponent", c, g)
        o.add(".pc_relators", c)
        o.add(".induced_pcgs", c, [g, member(pc)])
        w = c.free_group.identity
        for _ in range(R.randint(0, 6)):
            w *= R.choice(gens)**R.randint(-2, 3)
        o.add(".collected_word", c, w)
        o.add(".minimal_uncollected_subword", c, w)


def liealgebras(o):
    L = "sympy.liealgebras."
    letter = R.choice("ABCDEFGH")
    n = {"E": R.randint(5, 9), "F": R.randint(3, 4), "G": R.randint(1, 2)}.get(letter, R.randint(-1, 7))
    for f in ("cartan_type.CartanType", "dynkin_diagram.DynkinDiagram", "root_system.RootSystem",
              "weyl_group.WeylGroup"):
        o.add(L + f, R.choice([f"{letter}{n}", [letter, n]]))
    try:
        t = codec.resolve(L + "cartan_type.CartanType")([letter, n])
    except ValueError:
        t = None
    if t is None:
        return
    for f in ("rank", "dimension", "positive_roots", "roots", "basis", "lie_algebra", "dynkin_diagram",
              "highest_root"):
        o.add("." + f, t)
    o.add(".simple_root", t, R.randint(0, 9))
    o.add(".basic_root", t, R.randint(-3, 8), R.randint(-3, 8))
    r = codec.resolve(L + "root_system.RootSystem")(f"{letter}{n}")
    for f in ("simple_roots", "all_roots", "root_space", "dynkin_diagram"):
        o.add("." + f, r)
    o.add(".add_simple_roots", r, R.randint(0, 6), R.randint(0, 6))
    roots = list(r.all_roots().values())
    o.add(".add_as_roots", r, R.choice(roots), R.choice(roots))
    w = codec.resolve(L + "weyl_group.WeylGroup")(f"{letter}{n}")
    for f in ("generators", "group_name", "coxeter_diagram") + (() if letter in "ABCD" else ("group_order",)):
        o.add("." + f, w)
    for _ in range(3):
        o.add(".element_order", w, "*".join(f"r{R.randint(1, n)}" for _ in range(R.randint(1, 6))))
    o.add(".delete_doubles", w, [str(R.randint(1, 2)) for _ in range(R.randint(0, 8))])


AREAS = [(liealgebras, 25), (ntheory, 14), (discrete, 12), (crypto, 10), (permutations, 22), (groups, 14), (small, 16), (words, 22),
         (presentations, 5)]


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--times", type=int, default=1)
    p.add_argument("--out", default=str(HERE / "diff" / "core_combi.json"))
    p.add_argument("--only")
    p.add_argument("--unstable", action="store_true", help="also what depends on PYTHONHASHSEED")
    a = p.parse_args()
    warnings.simplefilter("ignore")
    signal.signal(signal.SIGPROF, expire)
    codec._global_names()
    o = Out(2.0, not a.unstable, 60_000 if a.unstable else 9000)
    for area, times in AREAS:
        if a.only and area.__name__ not in a.only.split(","):
            continue
        for i in range(times*a.times):
            R.seed(f"{area.__name__} {a.seed} {i}")
            area(o)
    for (f, why) in o.left_out:
        print("left out", f, why, file=sys.stderr)
    body = [json.dumps(v, ensure_ascii=False) for v in o.vectors]
    pathlib.Path(a.out).write_text("[\n" + ",\n".join(body) + "\n]\n")
    print(f"wrote {a.out} ({len(body)} vectors)")


if __name__ == "__main__":
    main()
