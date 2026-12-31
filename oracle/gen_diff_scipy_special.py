"""Generate test vectors for `scipy.special`.

    python oracle/gen_diff_scipy_special.py

Writes oracle/diff/scipy_special.json: `[name, arguments, values]`, replayed by
`crates/rsympy-scipy/tests/special.rs`. An int among the arguments is an int
for scipy as well (its polynomials have another method for those). A complex
number is `[real, imag]`; its values are the parts of each value in turn.

Run with a Python that has scipy, or nothing is written.
"""

import json
import math
import pathlib
import random
import sys

try:
    import numpy
    from scipy import special
except ImportError:
    print("scipy is not here: the vectors stay as they are")
    sys.exit(0)

OUT = pathlib.Path(__file__).with_name("diff") / "scipy_special.json"
R = random.Random(20261225)

EDGES = [0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 10.0, 35.5, 100.0, 170.5, 1000.0, 1e9]
EDGES += [-0.5, -1.0, -1.5, -2.0, -3.0, -10.0, -35.5, -170.5, 1e-12, -1e-12]
EDGES += [math.inf, -math.inf, math.nan]


def near(n):
    """Numbers of many sizes, mostly of common ones."""
    out = [R.uniform(-4, 4) for _ in range(n)]
    out += [R.uniform(-40, 40) for _ in range(n)]
    return out + [R.uniform(-300, 300) for _ in range(n // 3)]


def positive(high=20.0):
    return R.choice([R.uniform(0, 1.5), R.uniform(0, 5), R.uniform(0, high)])


ONE = ("gamma gammaln rgamma erf erfc expi exp1 sici psi fresnel airy zeta "
       "cosm1 expm1 log1p factorial").split()
TWO = "beta poch binom gammainc gammaincc jv yv iv kv powm1 polygamma zeta".split()


def arguments():
    for name in ONE:
        for x in EDGES + near(30):
            yield name, [x]
    for x in (102.9, 103.7, -2e5, -2e6):
        yield "airy", [x]
    for name in TWO:
        for _ in range(110):
            a, x = positive(60), positive(60)
            if name in ("beta", "poch", "binom", "powm1"):
                a, x = (v * R.choice([1, 1, -1]) for v in (a, x))
            if name in ("jv", "yv", "iv", "kv") and R.random() < 0.7:
                a = float(R.randint(-6, 12))
            if name in ("jv", "iv") and a == int(a):
                x *= R.choice([1, -1])
            if name == "polygamma":
                a = R.randint(0, 6)
            if name in ("gammainc", "gammaincc") and R.random() < 0.3:
                a = R.uniform(20, 400)
                x = a * R.uniform(0.7, 1.4)
            if name == "zeta":
                a += 1
            if name == "binom" and R.random() < 0.5:
                a, x = float(R.randint(0, 40)), float(R.randint(0, 40))
            if name == "poch" and R.random() < 0.5:
                x = float(round(x))
            yield name, [a, x]
        for a in (0.0, 1.0, 2.5):
            for x in (0.0, 1.0, math.inf, math.nan):
                yield name, [int(a) if name == "polygamma" else a, x]
    for _ in range(60):
        yield "spherical_jn", [R.randint(0, 9), positive(40)]
        yield "spherical_yn", [R.randint(0, 9), R.uniform(-30, 30)]
        yield "betainc", [positive(), positive(), R.random()]
        yield "lambertw", [R.uniform(-4, 9), R.choice([0, 0, 0, -1, 1, 2])]
        yield "lambertw", [R.uniform(-0.6, 0.6), R.choice([0, -1])]
        m, v = R.randint(-4, 5), R.choice([float(R.randint(0, 8)), R.uniform(0, 8)])
        yield "lpmv", [float(m), v, R.uniform(-1, 1)]
    for x in EDGES:
        yield "lambertw", [x, 0]
    for name, count in [("jacobi", 2), ("gegenbauer", 1), ("chebyt", 0),
                        ("chebyu", 0), ("legendre", 0), ("hermite", 0),
                        ("hermitenorm", 0), ("laguerre", 0), ("genlaguerre", 1)]:
        for i in range(60):
            n = R.randint(0, 12)
            if i % 4 == 0 and "hermite" not in name:
                n = R.uniform(0, 6)
            x = R.choice([R.uniform(-1, 1), R.uniform(-1, 1), R.uniform(-4, 4),
                          R.uniform(-1e-6, 1e-6)])
            if isinstance(n, float):
                x = R.uniform(-0.99, 0.99)
            yield "eval_" + name, [n, *(R.uniform(-0.9, 4) for _ in range(count)), x]


COMPLEX = {"gamma": 0, "loggamma": 0, "rgamma": 0, "psi": 0, "erf": 0, "erfc": 0, "expi": 0, "exp1": 0, "sici": 0,
           "fresnel": 0, "airy": 0, "jv": 1, "yv": 1, "iv": 1, "kv": 1, "eval_chebyt": 1, "eval_chebyu": 1,
           "eval_legendre": 1, "eval_laguerre": 1, "eval_genlaguerre": 2, "eval_gegenbauer": 2, "eval_jacobi": 3}


def complex_arguments():
    for name, reals in COMPLEX.items():
        for _ in range(25):
            z = complex(R.uniform(-8, 8), R.uniform(-4, 4))
            first = R.randint(0, 6) if name.startswith("eval_") else R.uniform(-5, 5)
            yield name, [first, *(R.uniform(0.1, 4) for _ in range(reals - 1))][:reals], z


def encode(x):
    x = float(x)
    return x if math.isfinite(x) else repr(x)


def main():
    out = []
    with numpy.errstate(all="ignore"):
        for name, args in arguments():
            value = getattr(special, name)(*args)
            if name == "lambertw":
                value = (value.real, value.imag)
            values = value if isinstance(value, tuple) else (value,)
            given = [a if isinstance(a, int) else encode(a) for a in args]
            out.append([name, given, [encode(v) for v in values]])
        for name, reals, z in complex_arguments():
            value = getattr(special, name)(*reals, z)
            values = value if isinstance(value, tuple) else (value,)
            parts = [encode(p) for v in values for p in (v.real, v.imag)]
            out.append([name, [*reals, [z.real, z.imag]], parts])
    lines = ",\n".join(json.dumps(v) for v in out)
    OUT.write_text("[\n" + lines + "\n]\n", encoding="utf-8")
    print(f"{len(out)} vectors")


if __name__ == "__main__":
    main()
