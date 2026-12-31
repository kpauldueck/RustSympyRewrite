"""Copies what SymPy does with matplotlib, as Python source that rsympy runs
once its own matplotlib is switched on (`parsing/matplotlib/`).

Without matplotlib rsympy answers as SymPy does without it, in Rust.

Usage (needs matplotlib 3.11.2 and numpy 2.5.5):
    python oracle/gen_tables_matplotlib_sources.py
"""

import ast
import importlib
import inspect
import sys

try:
    import matplotlib
except ImportError:
    print("matplotlib is not here: the sources stay as they are")
    sys.exit(0)

assert matplotlib.__version__ == "3.11.2"

from gen_tables_sources import OUT, Bare, base_method, imported

OUT = OUT.parent.parent / "matplotlib/sympy_sources.py"

# The functions and classes of each module, and `Class.method`.
WANTED = {
    "sympy.physics.control.control_plots":
        "pole_zero_plot step_response_plot impulse_response_plot ramp_response_plot "
        "bode_magnitude_plot bode_phase_plot bode_plot",
    "sympy.physics.quantum.circuitplot": "CircuitPlot circuit_plot",
    "sympy.physics.quantum.gate":
        "_max _min CGate.plot_gate UGate.plot_gate OneQubitGate.plot_gate XGate.plot_gate XGate.plot_gate_plus "
        "SwapGate.plot_gate",
    "sympy.plotting.backends.matplotlibbackend.matplotlib":
        "_str_or_latex _matplotlib_list MatplotlibBackend.__init__ MatplotlibBackend._create_figure "
        "MatplotlibBackend.get_segments MatplotlibBackend._process_series MatplotlibBackend.process_series "
        "MatplotlibBackend.show MatplotlibBackend.save MatplotlibBackend.close",
    "sympy.plotting.plotgrid":
        "PlotGrid._create_figure PlotGrid.close PlotGrid.show PlotGrid.save",
}


# (decorated: they do not say where they are from)
HOMES = {"latex": "from sympy.printing.latex import latex"}


def is_super(n):
    return isinstance(n, ast.Expr) and ast.unparse(n).startswith("super().__init__(")


def section(path, names):
    module = importlib.import_module(path)
    tree = ast.parse(inspect.getsource(module))
    bare = Bare(module.__package__)
    found = []
    for name in names:
        if "." in name:
            f = bare.visit(base_method(tree, name))
            # (Rust did that before)
            f.body = [n for n in f.body if not is_super(n)]
        else:
            f = bare.visit(next(n for n in tree.body if getattr(n, "name", None) == name))
        found.append(f)
    used = {n.id for f in found for n in ast.walk(f) if isinstance(n, ast.Name)}
    lines = [HOMES.get(n) or imported(module, n) for n in sorted(used - set(names))
             if n in vars(module) and n != "annotations"]
    return "\n".join([f"#: {path}", *lines, *(ast.unparse(ast.fix_missing_locations(f)) for f in found)])


if __name__ == "__main__":
    OUT.write_text("".join(section(p, names.split()) + "\n" for p, names in WANTED.items()))
