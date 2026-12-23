"""The classes of sympy.assumptions: the predicates of `Q`, and what
applying them makes."""

from sympy import Q
from sympy.assumptions.assume import AppliedPredicate, UndefinedPredicate
from sympy.assumptions.relation.binrel import AppliedBinaryRelation
from sympy.assumptions.wrapper import AssumptionsWrapper

PREDICATES = [type(getattr(Q, name)) for name in vars(type(Q)) if not name.startswith("__")]

CLASSES = [(cls.__name__, cls) for cls in PREDICATES] + [
    ("UndefinedPredicate", UndefinedPredicate),
    ("AppliedPredicate", AppliedPredicate),
    ("AppliedBinaryRelation", AppliedBinaryRelation),
    ("AssumptionsWrapper", AssumptionsWrapper),
]
