"""The classes of sympy.physics that rsympy models: every Basic class of its
modules (see oracle/gen_core_tables.py). A `ClassId` is the class's name, or
one of RENAMED where that name is taken."""

import importlib
import pkgutil

import sympy.physics
from sympy import Basic, adjoint

RENAMED = {
    "sympy.physics.quantum.density.Density": "QuantumDensity",
    "sympy.physics.quantum.tensorproduct.TensorProduct": "QuantumTensorProduct",
    "sympy.physics.quantum.cg.Wigner3j": "CGWigner3j",
    "sympy.physics.secondquant.Commutator": "SqCommutator",
    "sympy.physics.secondquant.Dagger": "SqDagger",
    "sympy.physics.secondquant.InnerProduct": "SqInnerProduct",
}


def classes():
    found = {}
    for m in sorted(pkgutil.walk_packages(sympy.physics.__path__, "sympy.physics."),
                    key=lambda m: m.name):
        if ".tests" in m.name or ".benchmarks" in m.name:
            continue
        module = importlib.import_module(m.name)
        for v in vars(module).values():
            if isinstance(v, type) and issubclass(v, Basic) and v.__module__ == m.name:
                found[f"{m.name}.{v.__qualname__}"] = v
    return [(RENAMED.get(path, v.__name__.lstrip("_")), v) for path, v in sorted(found.items())]


CLASSES = classes()
TAGS = []

# (importing sympy.physics.quantum renames this class to "Dagger" and gives it
# a repr of its own)
adjoint.__name__ = "adjoint"
del adjoint._sympyrepr
