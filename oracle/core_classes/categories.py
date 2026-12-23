"""The classes of sympy.categories that rsympy models (see oracle/gen_core_tables.py)."""

from sympy.categories import baseclasses

CLASSES = [
    ("CategoryObject", baseclasses.Object),
    ("NamedMorphism", baseclasses.NamedMorphism),
    ("IdentityMorphism", baseclasses.IdentityMorphism),
    ("CompositeMorphism", baseclasses.CompositeMorphism),
    ("Category", baseclasses.Category),
    ("Diagram", baseclasses.Diagram),
]

TAGS = []
