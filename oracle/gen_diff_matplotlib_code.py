"""Generate test vectors for Python code that draws with matplotlib.

    python oracle/gen_diff_matplotlib_code.py

Writes oracle/diff/matplotlib_code.json: for each script of `SCRIPTS` what the
renderer of `matplotlib_log.py` is told to draw for the figure `fig`, and what `repr` gives for expressions (`crates/rsympy/tests/matplotlib_code.rs` replays them).

Run with a Python that has matplotlib 3.11.2, or nothing is written.
"""

import ast
import json
import os
import pathlib
import sys

os.environ["NPY_DISABLE_CPU_FEATURES"] = "X86_V3 X86_V4 AVX512_ICL AVX512_SPR"

try:
    import matplotlib
except ImportError:
    print("matplotlib is not here: the vectors stay as they are")
    sys.exit(0)

import matplotlib_log

assert matplotlib.__version__ == "3.11.2"
OUT = pathlib.Path(__file__).with_name("diff") / "matplotlib_code.json"
BEFORE = """
import numpy as np
import matplotlib
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle, Circle, Polygon
from matplotlib.collections import LineCollection
from matplotlib.colors import ListedColormap
from matplotlib.gridspec import GridSpec
import mpl_toolkits.mplot3d.art3d as art3d
x = np.linspace(-3, 3, 13)
X, Y = np.meshgrid(np.linspace(-2, 2, 9), np.linspace(-1, 2, 7))
fig, ax = plt.subplots()
"""

SCRIPTS = pathlib.Path(__file__).with_name("matplotlib_scripts.txt")


def run(number, script):
    """Its statements, each with what `repr` gives where that is a value."""
    matplotlib.pyplot.close("all")
    scope = {}
    exec(BEFORE, scope)
    statements = []
    for node in ast.parse(script).body:
        code, shown = ast.get_source_segment(script, node), None
        if isinstance(node, ast.Expr):
            value = eval(code, scope)
            if isinstance(value, (bool, int, float, str, tuple)) and "get_" in code or "len" in code:
                shown = repr(value)
        else:
            exec(code, scope)
        statements.append([code, shown])
    return {"number": number, "code": statements, "log": matplotlib_log.log(scope["fig"])}


def main():
    import matplotlib.pyplot  # noqa: F401
    import warnings

    warnings.simplefilter("ignore")
    scripts = [s.strip("\n") for s in SCRIPTS.read_text().split("\n---\n")]
    cases = [run(i, s) for i, s in enumerate(scripts) if s]
    text = ",\n".join(json.dumps(c, ensure_ascii=False) for c in cases)
    OUT.write_text(f'{{"before": {json.dumps(BEFORE.strip().splitlines())}, "cases": [\n{text}\n]}}\n')
    print(len(cases), "scripts,", sum(len(c["log"]) for c in cases), "lines")


if __name__ == "__main__":
    main()
