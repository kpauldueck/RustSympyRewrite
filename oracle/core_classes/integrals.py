"""The classes of sympy.integrals, sympy.concrete, sympy.holonomic,
hyperexpand and gammasimp that rsympy models (see oracle/gen_core_tables.py)."""

import sympy as sp
from sympy.concrete.expr_with_intlimits import ExprWithIntLimits
from sympy.concrete.expr_with_limits import AddWithLimits, ExprWithLimits
from sympy.integrals.risch import NonElementaryIntegral
from sympy.simplify.gammasimp import _rf
from sympy.simplify.hyperexpand import G_Function, Hyper_Function

CLASSES = [
    ("HyperFunction", Hyper_Function),
    ("GFunction", G_Function),
    # (stands for ratios of gammas while gammasimp works)
    ("Rf", _rf),
    ("LaplaceTransform", sp.LaplaceTransform),
    ("InverseLaplaceTransform", sp.InverseLaplaceTransform),
    ("MellinTransform", sp.MellinTransform),
    ("InverseMellinTransform", sp.InverseMellinTransform),
    ("FourierTransform", sp.FourierTransform),
    ("InverseFourierTransform", sp.InverseFourierTransform),
    ("SineTransform", sp.SineTransform),
    ("InverseSineTransform", sp.InverseSineTransform),
    ("CosineTransform", sp.CosineTransform),
    ("InverseCosineTransform", sp.InverseCosineTransform),
    ("HankelTransform", sp.HankelTransform),
    ("InverseHankelTransform", sp.InverseHankelTransform),
    ("NonElementaryIntegral", NonElementaryIntegral),
    ("ExprWithLimits", ExprWithLimits),
    ("AddWithLimits", AddWithLimits),
    ("ExprWithIntLimits", ExprWithIntLimits),
]

TAGS = []
