"""Differential vectors for sympy.utilities: iterables on odd inputs (items
that are not hashable or equal but of other types, iterators, strings, dicts,
sizes out of range), partitions of multisets with the traverser's state, and
the strings of misc and source.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_iterables.py

Writes oracle/diff/core_iterables.json, replayed by
crates/rsympy-core/tests/diff_iterables.rs, and core_iterables_continued.json
(continued_fraction_reduce, which calls solve), replayed by
crates/rsympy-solvers/tests/diff_continued.rs. Every vector is a piece of Python
as in oracle/pycode.py (ITERABLES_SEED and ITERABLES_COUNT change the
generator, ITERABLES_OUT names another area, for a throwaway comparison).
"""

import os
import signal

import pycode
from exprenc import write

IT = "sympy.utilities.iterables."
EN = "sympy.utilities.enumerative."
MISC = "sympy.utilities.misc."

HASHABLE = ["0", "1", "2", "3", "1", "2", "x", "y", "'a'", "'b'", "None", "True", "1.0", "(1, 2)", "()", "Integer(1)", "x + 1", "-1"]
INTS = ["0", "1", "2", "3", "4", "1", "2"]
UNHASHABLE = ["[1]", "[]", "[1, 2]", "{1: 2}", "[x]", "([1], 2)"]


def use(*names, module=IT):
    return {"use": {n: module + n for n in names}}


def items(p, pool, low=0, high=5):
    return [p.pick(pool) for _ in range(p.rng.randint(low, high))]


def seq(p, pool=None, low=0, high=5, kinds=("list", "list", "tuple", "str", "iter")):
    """A sequence's text."""
    kind = p.pick(kinds)
    if kind == "str":
        return repr("".join(p.rng.choice("aabbc1") for _ in range(p.rng.randint(low, high))))
    if pool is None:
        pool = p.pick([HASHABLE, INTS, INTS, HASHABLE + UNHASHABLE])
    v = items(p, pool, low, high)
    if kind == "tuple":
        return "(" + "".join(i + ", " for i in v) + ")"
    text = "[" + ", ".join(v) + "]"
    return f"iter({text})" if kind == "iter" else text


def small(p, low=-1, high=4):
    return p.rng.randint(low, high)


def uniq_codes(p):
    s = seq(p, high=7)
    yield f"list(uniq({s}))", use("uniq")
    yield f"has_dups({s})", use("has_dups")
    yield f"has_variety({s})", use("has_variety")
    yield f"list(uniq({s}, [{', '.join(items(p, UNHASHABLE, 0, 2))}]))", use("uniq")
    made = f"[f.remove(i) for i in uniq(f)]" if p.chance(0.5) else "[f.append(i) for i in uniq(f)]"
    yield made, {**use("uniq"), "let": [["f", seq(p, kinds=("list",), low=0, high=3)]]}
    yield p.pick(["list(uniq(5))", "list(uniq(None))", "uniq(5) is None", "has_dups(5)", "has_dups(iter([[1], [1]]))"]), use("uniq", "has_dups")


def nested(p, depth=2):
    v = [nested(p, depth - 1) if depth and p.chance(0.4) else p.pick(HASHABLE) for _ in range(p.rng.randint(0, 3))]
    return "[" + ", ".join(v) + "]" if p.chance(0.6) else "(" + "".join(i + ", " for i in v) + ")"


def shape_codes(p):
    n = nested(p, 3)
    yield f"flatten({n})", use("flatten")
    yield f"flatten({n}, levels={small(p)})", use("flatten")
    yield f"flatten({n}, cls={p.pick(['tuple', 'list', '(list, tuple)', 'Tuple'])})", use("flatten")
    yield f"flatten({p.pick(['5', repr('ab'), '{1: 2}', '{1: [2]}', 'Tuple(1, Tuple(2, 3))', '[Tuple(1, x), {2}]', 'None'])})", use("flatten")
    s = seq(p, high=8, kinds=("list", "tuple", "str"))
    yield f"unflatten({s}, {small(p, -1, 4)})", use("unflatten")
    yield f"unflatten({s})", use("unflatten")
    how = p.pick(["[2]", "(2,)", "(1, [1])", "([1], 1)", "[[2], 1]", "(1, (1, [1]))", "[0]", "[]", "[-1]", "3", "([2],)", "(1, {1})"])
    s = seq(p, high=8, kinds=("list", "tuple"))
    yield f"reshape({s}, {how})", use("reshape")
    s = seq(p, high=7)
    yield f"group({s})", use("group")
    yield f"group({s}, multiple=False)", use("group")
    yield f"list(runs({s}))", use("runs")
    yield f"multiset({s})", use("multiset")
    s = seq(p, high=4)
    yield f"list(prefixes({s}))", use("prefixes")
    yield f"list(postfixes({s}))", use("postfixes")
    a, b, c = (seq(p, INTS, high=4, kinds=("list", "tuple", "str")) for _ in range(3))
    for f in ("common_prefix", "common_suffix"):
        yield f"{f}({p.pick(['', a, f'{a}, {b}', f'{a}, {b}, {c}', f'{a}, {a}, {a}'])})", use(f)
    yield f"list(roundrobin({p.pick(['', a, f'{a}, {b}', f'{a}, {b}, {c}'])}))", use("roundrobin")
    yield f"dict_merge({p.pick(['', '{1: 2}', '{1: 2}, {1: 3, 2: 1}', '{1: 2}, 5', '{x: 1}, {}, {y: 2, x: 3}'])})", use("dict_merge")
    s = seq(p)
    yield f"take({s}, {small(p)})", use("take")
    for f in ("rotate_left", "rotate_right"):
        yield f"{f}({seq(p, kinds=('list', 'tuple', 'str'))}, {small(p, -7, 7)})", use(f)
    yield f"list(rotations({seq(p, kinds=('list', 'tuple', 'str'))}, {p.pick(['1', '-1', '2', '0'])}))", use("rotations")
    s = seq(p, INTS, high=6, kinds=("list", "tuple", "str"))
    yield f"least_rotation({s})", use("least_rotation")
    yield f"minlex({s})", use("minlex")
    yield f"minlex({s}, directed=False)", use("minlex")
    yield f"minlex({s}, key={p.pick(['lambda x: -x', 'str'])})", use("minlex")
    s = seq(p, kinds=("list", "tuple", "str"), high=7)
    yield f"is_palindromic({s})", use("is_palindromic")
    yield f"is_palindromic({s}, {small(p, -8, 8)}, {p.pick(['None', small(p, -8, 8)])})", use("is_palindromic")


def test_codes(p):
    o = p.pick([seq(p), "5", "None", "x", "Tuple(1)", "{1: 2}", "{1}", "FiniteSet(1, 2)", "Interval(0, 1)", "range(3)", "Matrix([1])",
                "x + y", "'ab'", "Dict({1: 2})", "S.Integers", "b'a'", "1.5", "ImmutableMatrix([1])", "S.EmptySet", "list", "Symbol"])
    yield f"iterable({o})", use("iterable")
    yield f"iterable({o}, exclude={p.pick(['None', 'str', '(str, list)', 'dict', '()', 'Tuple'])})", use("iterable")
    yield f"is_sequence({o})", use("is_sequence")
    yield f"is_sequence({o}, include={p.pick(['None', 'str', 'set', '(set, dict)', 'FiniteSet'])})", use("is_sequence")
    s = seq(p, INTS + ["x"], high=6)
    key = p.pick(["lambda i: i in (1, 2)", "lambda i: str(i)", "lambda i: None", "lambda i: i == 1", "lambda i: [i]"])
    yield f"dict(sift({s}, {key}))", use("sift")
    yield f"sift({s}, {key}, binary=True)", use("sift")
    keys = p.pick(["lambda a: a", "lambda a: 1", "[lambda a: a % 2, lambda a: -a]", "[lambda a: a % 2]", "None", "[]", "(lambda a: 0,)", "str"])
    pool = p.pick([INTS, ["x", "y", "x*y", "x + 1", "2"], ["1", "True", "1.0", "2"]])
    for flags in ("", ", default=False", ", warn=True", ", default=False, warn=True"):
        yield f"list(ordered({seq(p, pool)}, {keys}{flags}))", {}


def number_codes(p):
    n = p.rng.randint(-2, 20)
    bits = p.pick(["None", str(small(p, -1, 6)), "0"])
    yield f"ibin({n}, {bits})", use("ibin")
    yield f"ibin({n}, {bits}, str=True)", use("ibin")
    yield f"[list(ibin({small(p, -1, 3)}, 'all')), list(ibin({small(p, 0, 3)}, '', str=True))]", use("ibin")
    n, m, k = small(p, -1, 7), p.pick(["None", small(p, -1, 5)]), p.pick(["None", small(p, -1, 5)])
    yield f"list(partitions({n}, m={m}, k={k}))", use("partitions")
    yield f"list(partitions({n}, m={m}, k={k}, size=True))", use("partitions")
    yield f"list(ordered_partitions({n}, {m}, sort={p.pick(['True', 'False'])}))", use("ordered_partitions")
    yield f"list(binary_partitions({small(p, -1, 12)}))", use("binary_partitions")
    yield f"list(generate_bell({small(p, -1, 4)}))", use("generate_bell")
    yield f"list(generate_involutions({small(p, -1, 5)}))", use("generate_involutions")
    free = p.pick(["True", "False"])
    yield f"list(necklaces({small(p, -1, 5)}, {small(p, 0, 3)}, {free}))", use("necklaces")
    yield f"list(bracelets({small(p, -1, 5)}, {small(p, 0, 3)}))", use("bracelets")
    yield f"list(generate_oriented_forest({small(p, 0, 5)}))", use("generate_oriented_forest")


def combination_codes(p):
    s = seq(p, high=5)
    n = small(p, -1, 4)
    yield f"list(variations({s}, {n}, repetition={p.pick(['True', 'False'])}))", use("variations")
    k = p.pick(["None", str(small(p, -1, 3))])
    s = seq(p, high=4)
    yield f"list(subsets({s}, {k}, repetition={p.pick(['True', 'False'])}))", use("subsets")
    m = p.pick([seq(p, high=5), "{1: 2, 2: 1}", "{'a': 3}", "{x: 1, y: 2}", "{1: 0, 2: 2}", "{}"])
    yield f"list(multiset_combinations({m}, {n}))", use("multiset_combinations")
    yield f"list(multiset_permutations({m}))", use("multiset_permutations")
    yield f"list(multiset_permutations({m}, {n}))", use("multiset_permutations")
    m = p.pick([seq(p, high=5), str(small(p, -1, 5)), seq(p, INTS, high=5)])
    yield f"list(multiset_partitions({m}))", use("multiset_partitions")
    yield f"list(multiset_partitions({m}, {n}))", use("multiset_partitions")
    s = seq(p, high=5, kinds=("list", "tuple", "str"))
    for f in ("sequence_partitions", "sequence_partitions_empty"):
        yield f"list({f}({s}, {n}))", use(f)
    yield f"list(kbins({s}, {n}, ordered={p.pick(['None', '0', '1', '10', '11', '5'])}))", use("kbins")
    s = seq(p, high=5)
    yield f"list(multiset_derangements({s}))", use("multiset_derangements")
    yield f"list(generate_derangements({s}))", use("generate_derangements")
    t = seq(p, high=6, kinds=("list", "tuple", "str"))
    choice = p.pick(["lambda v: v[0]", "lambda v: v[len(v)//2]", "lambda v: v[len(v)//3]"])
    yield f"random_derangement({t}, {choice}, strict={p.pick(['True', 'False', 'False'])})", use("random_derangement")
    s = seq(p, ["0", "1", "x", "-2", "y + 1", "0"], high=3, kinds=("list", "tuple", "tuple"))
    yield f"list(permute_signs({s}))", use("permute_signs")
    yield f"list(signed_permutations({s}))", use("signed_permutations")
    parts = p.pick(["[0, 1, 0]", "[1, 1, 0]", "[0, 1, 2]", "[]", "[0, 0]"])
    yield f"_partition('abc', {parts}{p.pick(['', ', 2', ', 3', ', 1'])})", use("_partition")
    yield f"list(_set_partitions({small(p, 0, 4)}))", use("_set_partitions")
    a, b = seq(p, high=3), seq(p, high=3)
    yield f"list(iproduct({p.pick(['', a, f'{a}, {b}', '[1, 2], [3], [4, 5]', '5'])}))", use("iproduct")


def graph_codes(p):
    n = p.rng.randint(0, 5)
    v = list(range(n))
    e = [(p.pick(v), p.pick(v)) for _ in range(p.rng.randint(0, 6))] if v else []
    up = sorted({(a, b) for a, b in e if a < b})
    if p.chance(0.15):
        e = e + [(0, 9)]
    for f in ("strongly_connected_components", "connected_components"):
        yield f"{f}(({v}, {e}))", use(f)
    for made in (up, e):
        yield f"topological_sort(({v}, {made}))", use("topological_sort")
    yield f"topological_sort(({v}, {up}), key=lambda i: -i)", use("topological_sort")


def multiplicities(p, low=0):
    return [p.rng.randint(low, 3) for _ in range(p.rng.randint(0 if low < 1 else 1, 3))]


def enumerative_codes(p):
    names = use("MultisetPartitionTraverser", "PartComponent", "multiset_partitions_taocp", "list_visitor", "factoring_visitor",
                "part_key", module=EN)
    m = multiplicities(p, p.pick([-1, 0, 1, 1, 1]))
    lb, ub = small(p, -1, 4), small(p, -1, 5)
    for made in (f"multiset_partitions_taocp({m})", f"t.enum_all({m})", f"t.enum_small({m}, {ub})", f"t.enum_large({m}, {lb})",
                 f"t.enum_range({m}, {lb}, {ub})"):
        state = {**names, "let": [["t", "MultisetPartitionTraverser()"], ["g", made]]}
        yield "[list_visitor(s, 'abcd') for s in g]", state
        yield "[factoring_visitor(s, [2, 3, 5, x]) for s in g]", state
        yield "[str(s) for s in g] + [str(t.f), t.lpart, str(t.pstack), t.k1, t.k2, t.p1, t.discarded]", state
        # (each state is the same two lists)
        yield "[[str(s) for s in list(g)][:2], str(t.pstack)]", state
    state = {**names, "let": [["t", "MultisetPartitionTraverser()"]]}
    other = multiplicities(p, 1)
    yield f"[t.count_partitions({m}), t.count_partitions({other}), str(t.dp_map), str(t.dp_stack), t.pcount, t.lpart]", state
    yield f"[t.count_partitions_slow({m}), t.pcount, str(t.f), str(t.pstack)]", state
    yield f"[t._initialize_enumeration({m}), t.spread_part_multiplicity(), str(t.top_part()), t.decrement_part(t.top_part()), " \
          f"str(t.pstack), part_key(t.top_part())]", state
    yield f"[t._initialize_enumeration({m}), t.decrement_part_small(t.top_part(), {ub}), t.decrement_part_large(t.top_part(), " \
          f"{p.pick([0, 1])}, {lb}), t.decrement_part_range(t.top_part(), {lb}, {ub}), str(t.pstack), t.k1, t.k2, t.p1]", state
    yield "[PartComponent() == PartComponent(), PartComponent() != PartComponent(), PartComponent() == 1, str(PartComponent())]", names


def nt_codes(p):
    n = {"use": {f: "sympy.functions.combinatorial.numbers." + f for f in ("nT", "nC", "nP")}}
    m = p.pick([seq(p, INTS, high=8, kinds=("list", "tuple", "str")), "{1: 3, 2: 2}", "'aabbccddee'", "'aaaabbbbccccdddde'"])
    yield f"nT({m}, {p.pick(['None', '1', '2', '3', '4'])})", n


def word(p):
    return "".join(p.rng.choice(["a", "b", " ", "\n", "'", '"', "\\", "x+1", "word ", "%s"]) for _ in range(p.rng.randint(0, 12)))


def text_codes(p):
    w = word(p)
    yield f"rawlines({w!r})", use("rawlines", module=MISC)
    yield f"strlines({w!r}, c={p.rng.randint(5, 20)}, short={p.pick(['True', 'False'])})", use("strlines", module=MISC)
    yield f"strlines({w!r})", use("strlines", module=MISC)
    yield f"filldedent({w!r}, w={p.rng.randint(5, 30)})", use("filldedent", module=MISC)
    n = p.pick([p.rng.randint(-130, 130), "1.0", "x", "Integer(3)", "2.5", "'1'", "True", "Rational(4, 2)", "None"])
    yield f"ordinal({n})", use("ordinal", module=MISC)
    yield f"as_int({n})", use("as_int", module=MISC)
    yield f"as_int({n}, strict=False)", use("as_int", module=MISC)
    a = p.pick(["{'a': 'b', 'ab': 'c'}", "{'a': ''}", "{'aa': 'b', 'b': 'a'}", "{}"])
    yield f"replace({w!r}, {a})", use("replace", module=MISC)
    yield f"replace({w!r}, ('a', 'b'), ('b', 'a'))", use("replace", module=MISC)
    yield f"[translate({w!r}, d), str(d)]", {**use("translate", module=MISC), "let": [["d", a]]}
    b = p.pick(["'ab', 'ba'", "'ab', 'b'", "None, 'ab'", "'a', 'b', 'x'", "None, 'a', 'b'", "None"])
    yield f"translate({w!r}, {b})", use("translate", module=MISC)
    path = p.pick(["'sympy.core.basic.Basic'", "'abc'", "''", "'a.b'", "'.a'", "'a.'"])
    yield f"get_mod_func({path})", use("get_mod_func", module="sympy.utilities.source.")
    yield "[find_executable('no such file at all'), find_executable('no such file at all', '/nowhere:/')]", use("find_executable", module=MISC)


def continued_codes(p):
    """`continued_fraction_reduce`: with more than numbers in the period, it calls `solve`."""
    pool = p.pick([["1", "2", "5"], ["0", "-1", "2", "3"], ["Rational(1, 2)", "2", "sqrt(2)"], ["s", "2*s", "1", "2"], ["x", "1", "s"]])
    head, period = items(p, pool, 0, 3), items(p, pool, 0, 2)
    cf = ", ".join(head + [f"[{', '.join(period)}]"]*bool(period))
    yield f"continued_fraction_reduce([{cf}])", {
        **use("continued_fraction_reduce", module="sympy.ntheory.continued_fraction."),
        "let": [["s", "Symbol('s', integer=True, positive=True)"]]}


FAMILIES = [
    (uniq_codes, 45), (shape_codes, 30), (test_codes, 40), (number_codes, 30), (combination_codes, 30), (graph_codes, 20),
    (enumerative_codes, 14), (nt_codes, 40), (text_codes, 30),
]


class Slow(Exception):
    pass


def limited(run):
    """`run`, for code that SymPy may never finish."""
    def expire(*_):
        raise Slow

    def f(code, params):
        signal.signal(signal.SIGALRM, expire)
        signal.setitimer(signal.ITIMER_REAL, 2)
        try:
            return run(code, params)
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
    return f


if __name__ == "__main__":
    pycode.run = limited(pycode.run)
    seed, count = int(os.environ.get("ITERABLES_SEED", "5")), float(os.environ.get("ITERABLES_COUNT", "0.4"))
    name = os.environ.get("ITERABLES_OUT", "iterables")
    for area, families, doc in (
        (name, FAMILIES, "sympy.utilities: iterables, enumerative, misc and source"),
        (name + "_continued", [(continued_codes, 150)], "continued_fraction_reduce where it needs solve (tests of rsympy-solvers)"),
    ):
        made = pycode.vectors(families, seed, count)
        write(area, [v for v in made if v["out"] != {"error": "Slow"}], doc)
