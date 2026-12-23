"""The classes of sympy.liealgebras that rsympy models (see oracle/gen_core_tables.py)."""

from sympy.liealgebras.cartan_type import Standard_Cartan
from sympy.liealgebras.root_system import RootSystem
from sympy.liealgebras.type_a import TypeA
from sympy.liealgebras.type_b import TypeB
from sympy.liealgebras.type_c import TypeC
from sympy.liealgebras.type_d import TypeD
from sympy.liealgebras.type_e import TypeE
from sympy.liealgebras.type_f import TypeF
from sympy.liealgebras.type_g import TypeG
from sympy.liealgebras.weyl_group import WeylGroup

CLASSES = [
    ("StandardCartan", Standard_Cartan),
    ("TypeA", TypeA),
    ("TypeB", TypeB),
    ("TypeC", TypeC),
    ("TypeD", TypeD),
    ("TypeE", TypeE),
    ("TypeF", TypeF),
    ("TypeG", TypeG),
    ("RootSystem", RootSystem),
    ("WeylGroup", WeylGroup),
]

TAGS = []
