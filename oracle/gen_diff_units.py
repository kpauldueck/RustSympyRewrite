"""Vectors for sympy.physics.units, secondquant, wigner, paulialgebra and the
modules of sympy.physics with a few functions each (hydrogen, sho, qho_1d,
pring, matrices).

The same kind of vectors as gen_diff_combi.py, whose tools it uses, and with
the same options for a throwaway comparison:
    ... gen_diff_units.py --seed 7 --times 10 --out /tmp/x.json
    RSYMPY_COMBI=/tmp/x.json cargo test -p rsympy-core --test all diff_combi::
"""

import argparse
import json
import pathlib
import signal
import sys
import warnings

import gen_diff_combi as tools
from gen_diff_combi import R, Out, codec

from sympy import (  # noqa: E402
    Abs, Add, Derivative, Float, Function, I, Integer, Mul, Pow, Rational, S,
    Symbol, cos, exp, log, pi, sin, sqrt, symbols)
from sympy.physics import units as U  # noqa: E402
import sympy.physics.units.systems.cgs  # noqa: E402, F401 (defines cgs_gauss)
from sympy.physics.paulialgebra import Pauli  # noqa: E402
from sympy.physics.secondquant import (  # noqa: E402
    AntiSymmetricTensor, B, Bd, BBra, BKet, F, FBra, Fd, FKet)
from sympy.physics.units import prefixes as PX  # noqa: E402
from sympy.physics.units.dimensions import Dimension  # noqa: E402
from sympy.physics.units.quantities import Quantity  # noqa: E402

PH = "sympy.physics."
x, y, t = symbols("x y t")
f = Function("f")
QUANTITIES = sorted((q for q in vars(U).values() if isinstance(q, Quantity)), key=str)
QUANTITIES = list(dict.fromkeys(QUANTITIES))
MECHANICAL = [U.meter, U.kilometer, U.centimeter, U.inch, U.foot, U.second, U.minute, U.hour,
              U.kilogram, U.gram, U.newton, U.joule, U.watt, U.pascal, U.liter, U.speed_of_light,
              U.mile, U.hertz, U.millisecond, U.psi, U.G]
PREFIXES = [PX.kilo, PX.milli, PX.mega, PX.micro, PX.kibi, PX.mebi, PX.centi, PX.deca]
DIMENSIONS = [U.length, U.mass, U.time, U.force, U.energy, U.velocity, U.power, U.pressure,
              U.acceleration, U.volume, U.charge, U.current, U.voltage, U.temperature]
SYSTEMS = ["SI", "MKS", "MKSA", "cgs_gauss"]
PRINTERS = ["sympy.printing.str.sstr", "sympy.printing.latex.latex",
            "sympy.printing.pretty.pretty.pretty", "sympy.printing.repr.srepr"]

pick = R.choice


def number():
    return pick([Integer(1), Integer(2), Integer(-3), Integer(10), Rational(1, 2), Rational(7, 3),
                 sqrt(2), pi])


def power():
    return pick([1, 1, 1, 2, 3, -1, -1, -2, Rational(1, 2)])


def monomial(of, size=3):
    return Mul(number(), *[pick(of) ** power() for _ in range(R.randint(1, size))])


def printed(o, e):
    for p in PRINTERS:
        o.add(p, e)
    o.add(PRINTERS[2], e, use_unicode=True)


def conversions(o):
    of = pick([MECHANICAL, MECHANICAL, QUANTITIES])
    e = monomial(of)
    e = pick([e, e, e * pick([x, f(x), sin(x)]), e + monomial(of), Add(e, x), (e + pick(of)) ** 2,
              exp(e / pick(of)), Abs(e), e * pick(PREFIXES)])
    target = [pick(of) for _ in range(R.randint(1, 4))]
    target = pick([target, target, [U.meter, U.kilogram, U.second], [U.meter, U.gram, U.day],
                   target[0], [U.speed_of_light, U.hbar, U.G], [U.coulomb, U.joule, U.second]])
    o.add(PH + "units.util.convert_to", e, target)
    o.add(PH + "units.util.convert_to", e, target, pick(SYSTEMS))
    o.add(PH + "units.util.quantity_simplify", e)
    o.add(PH + "units.util.quantity_simplify", monomial(MECHANICAL) * pick(PREFIXES),
          across_dimensions=True, unit_system="SI")
    o.add(PH + "units.util.check_dimensions", e)
    o.add(PH + "units.util.check_dimensions",
          pick([x * U.meter, monomial(MECHANICAL), U.length + x]) + monomial(MECHANICAL + DIMENSIONS))
    o.add(PH + "units.find_unit", pick([pick(DIMENSIONS), pick(QUANTITIES), str(pick(QUANTITIES))[:4]]))
    printed(o, e)


def systems(o):
    system = U.UnitSystem.get_unit_system(pick(SYSTEMS))
    dims = system.get_dimension_system()
    e = monomial(pick([MECHANICAL, QUANTITIES]))
    e = pick([e, e + monomial(MECHANICAL), sin(e), log(e / pick(MECHANICAL)), Derivative(f(t), t) * e])
    for m in ("get_dimensional_expr", "_collect_factor_and_dimension"):
        o.add("." + m, system, e)
    for m in ("get_quantity_dimension", "get_quantity_scale_factor"):
        o.add("." + m, system, pick(QUANTITIES))
    d = monomial(DIMENSIONS, 2).replace(lambda a: a.is_Number and a < 0, lambda a: S(2))
    d = pick([pick(DIMENSIONS), Dimension(Mul(*[a.name ** power() for a in R.sample(DIMENSIONS, 2)])),
              Dimension(sin(pick([U.length.name, x, S(2)]))), d,
              Dimension(U.length.name ** x), Dimension(U.length.name + pick(DIMENSIONS).name)])
    for m in ("get_dimensional_dependencies", "is_dimensionless", "dim_can_vector", "dim_vector",
              "print_dim_base"):
        o.add("." + m, dims, d)
    o.add(".get_dimensional_dependencies", dims, d, mark_dimensionless=True)
    o.add(".equivalent_dims", dims, d, pick(DIMENSIONS))
    a, b = pick(DIMENSIONS), pick(DIMENSIONS + [x, S(2), pi, U.meter, 1, Float(2.5), pick(PREFIXES)])
    for op in ("__add__", "__sub__", "__mul__", "__truediv__"):
        o.add("." + op, a, b)
    o.add(".__pow__", a, pick([2, -1, x, Rational(1, 2), S.Half * x]))
    printed(o, pick([a, d, dims]))


def quantities(o):
    q, p = pick(QUANTITIES), pick(PREFIXES)
    other = pick([q, p, pick(PREFIXES), pick(QUANTITIES), x, S(2), 3, Rational(1, 3), sqrt(2)])
    for op in ("__mul__", "__truediv__"):
        o.add("." + op, p, other)
    o.add(".__mul__", q, other)
    o.add(".__pow__", p, pick([2, -1, 3]))
    for name in ("is_positive", "is_real", "is_nonzero", "is_commutative", "is_number", "is_zero",
                 "is_negative", "scale_factor", "dimension", "abbrev", "name", "is_prefixed",
                 "free_symbols"):
        o.add(".__getattribute__", pick([q, q**2]) if name[:3] == "is_" and name != "is_prefixed" else q, name)
    e = monomial(QUANTITIES) + pick([0, x, monomial(QUANTITIES)])
    o.add("sympy.functions.elementary.complexes.Abs", e)
    o.add("sympy.functions.elementary.miscellaneous.sqrt", monomial(QUANTITIES) ** 2)
    o.add(".subs", e, q, pick([x, S(2), pick(QUANTITIES), 1000 * U.meter]))
    o.add(".subs", x * e, x, pick([q, S(3)]))
    o.add(".diff", e * x, pick([x, q]))
    o.add(PH + "units.prefixes.prefix_unit", q, {str(a.abbrev): a for a in R.sample(PREFIXES, 3)})
    printed(o, pick([p, q * p, q / p * x, monomial(PREFIXES + QUANTITIES)]))


def half():
    return Rational(R.randint(0, 6), 2)


def wigner(o):
    W = PH + "wigner."

    def under(j):
        return j - R.randint(0, int(2 * j)) if R.random() < 0.95 else j - Rational(1, 2)

    j1, j2 = half(), half()
    j3 = abs(j1 - j2) + R.randint(0, int(2 * min(j1, j2)) + 1)
    m1, m2 = under(j1), under(j2)
    o.add(W + "wigner_3j", j1, j2, j3, m1, m2, pick([-m1 - m2, -m1 - m2, under(j3)]))
    o.add(W + "clebsch_gordan", j1, j2, j3, m1, m2, m1 + m2)
    o.add(W + "Wigner3j", j1, j2, j3, m1, m2, -m1 - m2)
    six = [half() for _ in range(6)]
    o.add(W + "wigner_6j", *six)
    o.add(W + "racah", *six)
    o.add(W + "wigner_6j", j1, j2, j3, j2, j1, pick([j3, S(0), S(1)]))
    o.add(W + "wigner_9j", j1, j2, j3, j1, j2, j3, pick([S(0), S(1)]), pick([S(0), S(1)]), S(1))
    ls = [R.randint(0, 4) for _ in range(3)]
    ms = [R.randint(-a, a) for a in ls]
    ms[2] = pick([-ms[0] - ms[1], ms[2]])
    o.add(W + "gaunt", *ls, *ms)
    o.add(W + "gaunt", *ls, *ms, prec=pick([15, 40]))
    o.add(W + "real_gaunt", *ls, *ms)
    o.add(W + "wigner_d_small", half() / 1, pick([x, pi / 2, pi, pi / 3, S(0)]))
    o.add(W + "wigner_d", pick([Rational(1, 2), S(1)]), x, pick([y, pi / 2]), pick([t, S(0)]))
    o.add(W + "dot_rot_grad_Ynm", R.randint(0, 2), R.randint(-1, 1), R.randint(0, 2), R.randint(-1, 1), x, y)


def single(o):
    n, l = R.randint(0, 5), R.randint(0, 4)
    m = R.randint(-l - 1, l)
    r = pick([x, Symbol("r", positive=True), S(2), Rational(1, 3), Float(1.5)])
    z = pick([1, 2, Symbol("Z"), 47])
    o.add(PH + "hydrogen.R_nl", n, l, r, z)
    o.add(PH + "hydrogen.Psi_nlm", n, l, m, r, pick([y, S(0), pi / 3]), pick([t, pi / 2]), z)
    o.add(PH + "hydrogen.E_nl", pick([n, x, -n]), z)
    o.add(PH + "hydrogen.E_nl_dirac", n, l, R.random() < 0.6, pick([1, 2, 20, 90]))
    o.add(PH + "hydrogen.E_nl_dirac", n, l, R.random() < 0.6, z, pick([Symbol("c"), S(137)]))
    o.add(PH + "sho.R_nl", pick([n, x]), l, pick([y, S(1), Rational(1, 2)]), r)
    o.add(PH + "sho.E_nl", pick([n, x]), l, pick([y, S(2)]))
    o.add(PH + "qho_1d.psi_n", n, r, pick([1, y]), pick([1, t]))
    o.add(PH + "qho_1d.E_n", pick([n, x]), pick([1, t]))
    o.add(PH + "qho_1d.coherent_state", n, pick([x, I, S(2)]))
    o.add(PH + "pring.wavefunction", pick([n, -n, x]), r)
    o.add(PH + "pring.energy", pick([n, x, Symbol("n", integer=True)]), y, r)
    o.add(PH + "matrices.msigma", R.randint(0, 4))
    o.add(PH + "matrices.mgamma", R.randint(0, 6), R.random() < 0.5)
    o.add(PH + "matrices.mdft", R.randint(1, 6))
    o.add(PH + "matrices.pat_matrix", pick([x, 2]), *[pick([y, 1, S(0), t]) for _ in "abc"])


def pauli(o):
    label = pick(["sigma", "sigma", "x"])
    a, b, c, d = (Pauli(R.randint(1, 3), pick([label, "sigma"])) for _ in "abcd")
    e = pick([a * b, a * b * c, a * b * c * d, x * a * b, a**2 * b, a**3, a * b + c * d,
              Mul(a, b, c, evaluate=False), I * a * b * c, (a + b) * c])
    o.add(PH + "paulialgebra.evaluate_pauli_product", e)
    o.add(".__mul__", a, b)
    o.add(".__pow__", a, pick([2, 3, -1, x, 5]))
    o.add(".expand", (a + b) * (c + pick([d, 1, x])))
    o.add(PH + "paulialgebra.delta", R.randint(1, 3), R.randint(1, 3))
    o.add(PH + "paulialgebra.epsilon", *(R.randint(1, 3) for _ in "abc"))
    printed(o, e)


def secondquant(o):
    Q = PH + "secondquant."
    below = symbols("i j k", below_fermi=True)
    above = symbols("a b c", above_fermi=True)
    general = symbols("p q r")
    index = [*below, *above, *general]
    n = R.randint(2, 4)
    ops = [pick([F, Fd])(pick(index)) for _ in range(n)]
    e = Mul(*ops)
    o.add(Q + "wicks", e)
    o.add(Q + "wicks", e, keep_only_fully_contracted=True, simplify_kronecker_deltas=True)
    o.add(Q + "NO", e)
    o.add(Q + "contraction", *ops[:2])
    o.add(Q + "Commutator", ops[0], pick([ops[1], ops[0], x * ops[1] + ops[-1]]))
    o.add(Q + "Dagger", pick([e, x * e + ops[0], I * e]))
    up, low = R.sample(index, 2), [pick(index) for _ in range(2)]
    tensor = AntiSymmetricTensor("v", tuple(up), tuple(R.sample(index, 2)))
    o.add(Q + "AntiSymmetricTensor", "v", tuple(up), tuple(low))
    o.add(Q + "evaluate_deltas",
          codec.resolve(Q + "wicks")(Mul(*ops[:2]), keep_only_fully_contracted=True) * tensor)
    occ = [R.randint(0, 3) for _ in range(2)]
    boson = [pick([B, Bd])(pick([0, 1, x])) for _ in range(R.randint(1, 3))]
    state = pick([BKet(occ), x * BKet(occ) + BKet([1, 1])])
    o.add(Q + "apply_operators", Mul(*boson) * state)
    o.add(Q + "apply_operators", BBra(occ) * Mul(*boson) * BKet(occ))
    o.add(Q + "apply_operators", Mul(*ops) * FKet(R.sample(index, 2)))
    o.add(Q + "InnerProduct", BBra(occ), BKet(pick([occ, occ[::-1]])))
    o.add(Q + "InnerProduct", FBra(up), FKet(pick([up, up[::-1], []])))
    for shown in (e, tensor, Mul(*boson), BKet(occ), FBra(up), Pow(ops[0], 2) if ops else e):
        printed(o, shown)


AREAS = [(conversions, 14), (systems, 10), (quantities, 10), (wigner, 10), (single, 10),
         (pauli, 5), (secondquant, 10)]


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--times", type=int, default=1)
    p.add_argument("--out", default=str(tools.HERE / "diff" / "core_units.json"))
    p.add_argument("--only")
    a = p.parse_args()
    warnings.simplefilter("ignore")
    signal.signal(signal.SIGPROF, tools.expire)
    codec._global_names()
    o = Out(2.0, True, 6000)
    for area, times in AREAS:
        if a.only and area.__name__ not in a.only.split(","):
            continue
        for i in range(times * a.times):
            R.seed(f"{area.__name__} {a.seed} {i}")
            try:
                area(o)
            except TypeError:
                pass  # (SymPy refuses to add up one of the inputs)
    for func, why in o.left_out:
        print("left out", func, why, file=sys.stderr)
    for v in o.vectors:
        # (a new Dummy's index is a running count)
        texts = codec.number_dummies(json.dumps(v["a"]), json.dumps(v["r"]))
        v["a"], v["r"] = map(json.loads, texts)
    body = [json.dumps(v, ensure_ascii=False) for v in o.vectors]
    pathlib.Path(a.out).write_text("[\n" + ",\n".join(body) + "\n]\n")
    print(f"wrote {a.out} ({len(body)} vectors)")


if __name__ == "__main__":
    main()
