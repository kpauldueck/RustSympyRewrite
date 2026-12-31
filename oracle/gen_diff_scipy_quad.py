"""Generate test vectors for `scipy.integrate.quad` and `optimize.brentq`.

    python oracle/gen_diff_scipy_quad.py

Writes oracle/diff/scipy_quad.json: `[function, a, b, limit, value, error,
evaluations, code]` and `[function, a, b, root]`, replayed by
`crates/rsympy-scipy/tests/quad.rs`, which knows the functions by their name.

Run with a Python that has scipy, or nothing is written.
"""

import json
import math
import pathlib
import sys
import warnings

try:
    from scipy import integrate, optimize
except ImportError:
    print("scipy is not here: the vectors stay as they are")
    sys.exit(0)

OUT = pathlib.Path(__file__).with_name("diff") / "scipy_quad.json"
inf = math.inf

FUNCTIONS = {
    "exp(-x)": lambda x: math.exp(-x),
    "exp(-x*x)": lambda x: math.exp(-x * x),
    "sqrt(|x|)": lambda x: math.sqrt(abs(x)),
    "1/sqrt(|x|)": lambda x: 1 / math.sqrt(abs(x)) if x else 0.0,
    "log(|x|)": lambda x: math.log(abs(x)) if x else 0.0,
    "sin(50*x)": lambda x: math.sin(50 * x),
    "1/x": lambda x: 1 / x if x else 0.0,
    "1/(1+x*x)": lambda x: 1 / (1 + x * x),
    "step": lambda x: 1.0 if x > 0.3 else 0.0,
    "x**3-2": lambda x: x * x * x - 2,
    "cos(x)": lambda x: math.cos(x),
    "sin(1/x)": lambda x: math.sin(1 / x) if x else 0.0,
    "zero": lambda x: 0.0,
    "x/(1+x)": lambda x: x / (1 + x) if x != -1 else 0.0,
}
INTERVALS = [(0, 1), (-1, 1), (0, 10), (0.1, 3.7), (-2, 0.5), (0, 200),
             (0, inf), (1, inf), (-inf, 0), (-inf, inf), (-inf, -1)]
ROOTS = [("x**3-2", 0, 5), ("cos(x)", 0, 3), ("log(|x|)", 0.1, 9), ("cos(x)", 1, 2),
         ("step", -1, 1), ("x**3-2", 1, 2), ("x**3-2", 1000, -1000), ("sin(50*x)", 0.05, 0.1)]


def encode(x):
    return x if math.isfinite(x) else repr(float(x))


def main():
    warnings.simplefilter("ignore")
    out = []
    for name, f in FUNCTIONS.items():
        for a, b in INTERVALS:
            for limit in (50, 7):
                try:
                    r = integrate._quadpack._qagse(f, a, b, (), 1, 1.49e-8, 1.49e-8, limit) \
                        if math.isfinite(a) and math.isfinite(b) else \
                        integrate._quadpack._qagie(
                            f, 0 if a == -b else a if b == inf else b,
                            2 if a == -b else 1 if b == inf else -1,
                            (), 1, 1.49e-8, 1.49e-8, limit)
                except OverflowError:
                    continue
                value, error, info, code = r
                out.append([name, encode(a), encode(b), limit,
                            encode(value), encode(error), info["neval"], code])
    for name, a, b in ROOTS:
        try:
            out.append([name, a, b, optimize.brentq(FUNCTIONS[name], a, b)])
        except ValueError:
            out.append([name, a, b, None])
    OUT.write_text("[\n" + ",\n".join(json.dumps(v) for v in out) + "\n]\n", encoding="utf-8")
    print(f"{len(out)} vectors")


if __name__ == "__main__":
    main()
