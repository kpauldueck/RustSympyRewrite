"""Generate rsympy-core's class and assumption tables from the pinned SymPy.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python .venv/bin/python oracle/gen_core_tables.py

Writes crates/rsympy-core/src/generated.rs. Everything in it is read off
live SymPy objects, so the Rust side never retypes SymPy's tables:

- the assumption facts and their compiled inference rules (the same
  `_assume_rules` object `FactKB.deduce_all_facts` runs on);
- for each SymPy class rsympy models: its name, `class_key()`, the abstract
  classes it is an instance of, its `default_assumptions` (already
  deduced) and which facts have an `_eval_is_*` handler, with the class that
  defines it;
- `ordering_of_classes`, which `Basic.compare` uses.

CI regenerates the file and fails if it differs from what is committed.
To model a new SymPy class, add it to CLASSES (and, if code needs to test
for it, an abstract base to TAGS), rerun, then port its handlers. The classes
of one area of SymPy (sympy.geometry, sympy.stats, ...) are in a file of their
own, oracle/core_classes/<area>.py, with a CLASSES and a TAGS list like those
here; the files are read in alphabetical order.
"""

import json
import pathlib
import runpy
import subprocess

import exprenc
from pack import Pool
import sympy as sp
from sympy.assumptions.wrapper import AssumptionsWrapper
import sympy.combinatorics
import sympy.sets.ordinals
import sympy.sets.setexpr
import sympy.matrices.expressions as mex
import sympy.matrices.expressions.applyfunc
from sympy.core import basic, numbers
from sympy.core.assumptions import _assume_defined, _assume_rules
from sympy.core.singleton import Singleton
from sympy.external.gmpy import GROUND_TYPES
from sympy.series import formal, fourier, sequences, series_class
from sympy.printing import rust

assert sp.__version__ == "1.14.0", sp.__version__
assert GROUND_TYPES == "python", "set SYMPY_GROUND_TYPES=python"

OUT = pathlib.Path(__file__).parent.parent / "crates" / "rsympy-core" / "src" / "generated.rs"

# (Rust ClassId variant, SymPy class). Order is the enum's order.
CLASSES = [
    ("Integer", numbers.Integer),
    ("Zero", numbers.Zero),
    ("One", numbers.One),
    ("NegativeOne", numbers.NegativeOne),
    ("Rational", numbers.Rational),
    ("Half", numbers.Half),
    ("Float", numbers.Float),
    ("Infinity", numbers.Infinity),
    ("NegativeInfinity", numbers.NegativeInfinity),
    ("NaN", numbers.NaN),
    ("ComplexInfinity", numbers.ComplexInfinity),
    ("ImaginaryUnit", numbers.ImaginaryUnit),
    ("Exp1", numbers.Exp1),
    ("Pi", numbers.Pi),
    ("EulerGamma", numbers.EulerGamma),
    ("Catalan", numbers.Catalan),
    ("GoldenRatio", numbers.GoldenRatio),
    ("TribonacciConstant", numbers.TribonacciConstant),
    ("Symbol", sp.Symbol),
    ("Dummy", sp.Dummy),
    ("Wild", sp.Wild),
    ("DeferredVector", sp.DeferredVector),
    ("Add", sp.Add),
    ("Mul", sp.Mul),
    ("Pow", sp.Pow),
    # f(x) for an undefined f: SymPy makes a class per name, so the name is
    # data here and `class_name()` reads it from the node.
    ("AppliedUndef", sp.core.function.AppliedUndef),
    ("Exp", sp.exp),
    ("Log", sp.log),
    ("Sin", sp.sin),
    ("Cos", sp.cos),
    ("Tan", sp.tan),
    ("Cot", sp.cot),
    ("Sec", sp.sec),
    ("Csc", sp.csc),
    ("Asin", sp.asin),
    ("Acos", sp.acos),
    ("Atan", sp.atan),
    ("Acot", sp.acot),
    ("Asec", sp.asec),
    ("Acsc", sp.acsc),
    ("Sinc", sp.sinc),
    ("Sinh", sp.sinh),
    ("Cosh", sp.cosh),
    ("Tanh", sp.tanh),
    ("Abs", sp.Abs),
    ("Sign", sp.sign),
    ("Re", sp.re),
    ("Im", sp.im),
    ("Arg", sp.arg),
    ("Conjugate", sp.conjugate),
    ("Floor", sp.floor),
    ("Ceiling", sp.ceiling),
    ("Frac", sp.frac),
    ("Factorial", sp.factorial),
    ("Binomial", sp.binomial),
    ("Mod", sp.Mod),
    ("Min", sp.Min),
    ("Max", sp.Max),
    ("Rem", sp.Rem),
    ("Asinh", sp.asinh),
    ("Acosh", sp.acosh),
    ("Atanh", sp.atanh),
    ("Coth", sp.coth),
    ("Atan2", sp.atan2),
    ("Gamma", sp.gamma),
    ("RisingFactorial", sp.RisingFactorial),
    ("FallingFactorial", sp.FallingFactorial),
    ("KroneckerDelta", sp.KroneckerDelta),
    ("Heaviside", sp.Heaviside),
    ("DiracDelta", sp.DiracDelta),
    ("Piecewise", sp.Piecewise),
    ("ExprCondPair", sp.functions.elementary.piecewise.ExprCondPair),
    ("Lambda", sp.Lambda),
    ("Derivative", sp.Derivative),
    ("Subs", sp.Subs),
    ("Integral", sp.Integral),
    ("Sum", sp.Sum),
    ("Product", sp.Product),
    ("Limit", sp.Limit),
    ("Order", sp.Order),
    ("Equality", sp.Eq),
    ("Unequality", sp.Ne),
    ("StrictLessThan", sp.StrictLessThan),
    ("LessThan", sp.LessThan),
    ("StrictGreaterThan", sp.StrictGreaterThan),
    ("GreaterThan", sp.GreaterThan),
    ("BooleanTrue", sp.logic.boolalg.BooleanTrue),
    ("BooleanFalse", sp.logic.boolalg.BooleanFalse),
    ("And", sp.And),
    ("Or", sp.Or),
    ("Not", sp.Not),
    ("Tuple", sp.Tuple),
    ("Str", sp.core.symbol.Str),
    ("Interval", sp.Interval),
    ("FiniteSet", sp.FiniteSet),
    ("Union", sp.Union),
    ("Intersection", sp.Intersection),
    ("Complement", sp.Complement),
    ("EmptySet", sp.sets.sets.EmptySet),
    ("Range", sp.Range),
    ("Indexed", sp.Indexed),
    ("IndexedBase", sp.IndexedBase),
    ("Idx", sp.Idx),
    ("AccumulationBounds", sp.AccumBounds),
    ("IdentityFunction", sp.functions.elementary.miscellaneous.IdentityFunction),
    ("WildFunction", sp.core.function.WildFunction),
    ("Xor", sp.Xor),
    ("Nand", sp.Nand),
    ("Nor", sp.Nor),
    ("Xnor", sp.logic.boolalg.Xnor),
    ("Implies", sp.Implies),
    ("Equivalent", sp.Equivalent),
    ("ITE", sp.ITE),
    ("Exclusive", sp.logic.boolalg.Exclusive),
    ("ExpPolar", sp.exp_polar),
    ("LambertW", sp.LambertW),
    ("Transpose", sp.transpose),
    ("Adjoint", sp.adjoint),
    ("PolarLift", sp.polar_lift),
    ("PeriodicArgument", sp.periodic_argument),
    ("PrincipalBranch", sp.principal_branch),
    ("Acoth", sp.acoth),
    ("Sech", sp.sech),
    ("Csch", sp.csch),
    ("Asech", sp.asech),
    ("Acsch", sp.acsch),
    ("Subfactorial", sp.subfactorial),
    ("Factorial2", sp.factorial2),
    ("Fibonacci", sp.fibonacci),
    ("Lucas", sp.lucas),
    ("Tribonacci", sp.tribonacci),
    ("Bernoulli", sp.bernoulli),
    ("Bell", sp.bell),
    ("Harmonic", sp.harmonic),
    ("Euler", sp.euler),
    ("CatalanNumber", sp.catalan),
    ("Genocchi", sp.genocchi),
    ("Andre", sp.andre),
    ("Partition", sp.partition),
    ("Motzkin", sp.motzkin),
    ("DivisorSigma", sp.divisor_sigma),
    ("LegendreSymbol", sp.legendre_symbol),
    ("JacobiSymbol", sp.jacobi_symbol),
    ("KroneckerSymbol", sp.kronecker_symbol),
    ("Mobius", sp.mobius),
    ("Primenu", sp.primenu),
    ("Primeomega", sp.primeomega),
    ("Totient", sp.totient),
    ("ReducedTotient", sp.reduced_totient),
    ("Primepi", sp.primepi),
    ("Loggamma", sp.loggamma),
    ("Polygamma", sp.polygamma),
    ("Digamma", sp.digamma),
    ("Trigamma", sp.trigamma),
    ("Lowergamma", sp.lowergamma),
    ("Uppergamma", sp.uppergamma),
    ("Zeta", sp.zeta),
    ("LeviCivita", sp.LeviCivita),
    ("Chebyshevt", sp.chebyshevt),
    ("Chebyshevu", sp.chebyshevu),
    ("UniversalSet", sp.sets.sets.UniversalSet),
    ("SymmetricDifference", sp.SymmetricDifference),
    ("ProductSet", sp.ProductSet),
    ("Naturals", sp.sets.fancysets.Naturals),
    ("Naturals0", sp.sets.fancysets.Naturals0),
    ("Integers", sp.sets.fancysets.Integers),
    ("Rationals", sp.sets.fancysets.Rationals),
    ("Reals", sp.sets.fancysets.Reals),
    ("Complexes", sp.sets.fancysets.Complexes),
    ("CartesianComplexRegion", sp.sets.fancysets.CartesianComplexRegion),
    ("ImageSet", sp.ImageSet),
    ("ConditionSet", sp.ConditionSet),
    ("PowerSet", sp.PowerSet),
    ("Contains", sp.Contains),
    ("Dict", sp.Dict),
    ("EmptySequence", sequences.EmptySequence),
    ("SeqExpr", sequences.SeqExpr),
    ("SeqPer", sequences.SeqPer),
    ("SeqFormula", sequences.SeqFormula),
    ("RecursiveSeq", sequences.RecursiveSeq),
    ("SeqExprOp", sequences.SeqExprOp),
    ("SeqAdd", sequences.SeqAdd),
    ("SeqMul", sequences.SeqMul),
    ("FourierSeries", fourier.FourierSeries),
    ("FiniteFourierSeries", fourier.FiniteFourierSeries),
    ("FormalPowerSeries", formal.FormalPowerSeries),
    ("FiniteFormalPowerSeries", formal.FiniteFormalPowerSeries),
    ("FormalPowerSeriesProduct", formal.FormalPowerSeriesProduct),
    ("FormalPowerSeriesCompose", formal.FormalPowerSeriesCompose),
    ("FormalPowerSeriesInverse", formal.FormalPowerSeriesInverse),
    ("Coeff", formal.Coeff),
    ("Basic", sp.Basic),
    ("AppliedPredicate", sp.assumptions.assume.AppliedPredicate),
    ("AppliedBinaryRelation", sp.assumptions.relation.binrel.AppliedBinaryRelation),
    ("UndefinedPredicate", sp.assumptions.assume.UndefinedPredicate),
    # the classes of Q.positive, Q.gt, ...
    *((cls.__name__, cls) for cls in sorted(
        {type(getattr(sp.Q, n)) for n in dir(type(sp.Q)) if not n.startswith("_")},
        key=lambda cls: cls.__name__)),
    ("AssumptionsWrapper", AssumptionsWrapper),
    ("TypeCast", rust.TypeCast),
    ("FloatFloor", rust.float_floor),
    ("FloatCeiling", rust.float_ceiling),
    ("Permutation", sp.combinatorics.Permutation),
    ("AppliedPermutation", sp.combinatorics.permutations.AppliedPermutation),
    ("UnevaluatedExpr", sp.UnevaluatedExpr),
    ("UdivisorSigma", sp.functions.combinatorial.numbers.udivisor_sigma),
    ("DisjointUnion", sp.sets.sets.DisjointUnion),
    ("Ordinal", sp.sets.ordinals.Ordinal),
    ("OmegaPower", sp.sets.ordinals.OmegaPower),
    ("OrdinalZero", sp.sets.ordinals.OrdinalZero),
    ("OrdinalOmega", sp.sets.ordinals.OrdinalOmega),
    ("SetExpr", sp.sets.setexpr.SetExpr),
    ("PolarComplexRegion", sp.sets.fancysets.PolarComplexRegion),
    # `Expr(x)`, ...: instances of the base classes themselves
    ("AtomBase", sp.Atom),
    ("ExprBase", sp.Expr),
    ("BooleanBase", sp.logic.boolalg.Boolean),
    ("SetBase", sp.Set),
    ("Erf", sp.erf),
    ("Erfc", sp.erfc),
    ("Erfi", sp.erfi),
    ("Erf2", sp.erf2),
    ("Erfinv", sp.erfinv),
    ("Erfcinv", sp.erfcinv),
    ("Erf2inv", sp.erf2inv),
    ("Ei", sp.Ei),
    ("Expint", sp.expint),
    ("Li", sp.li),
    ("LiOffset", sp.Li),
    ("Si", sp.Si),
    ("Ci", sp.Ci),
    ("Shi", sp.Shi),
    ("Chi", sp.Chi),
    ("Fresnels", sp.fresnels),
    ("Fresnelc", sp.fresnelc),
    ("DirichletEta", sp.dirichlet_eta),
    ("RiemannXi", sp.riemann_xi),
    ("Stieltjes", sp.stieltjes),
    ("Polylog", sp.polylog),
    ("Lerchphi", sp.lerchphi),
    ("Beta", sp.beta),
    ("Betainc", sp.betainc),
    ("BetaincRegularized", sp.betainc_regularized),
    ("Besselj", sp.besselj),
    ("Bessely", sp.bessely),
    ("Besseli", sp.besseli),
    ("Besselk", sp.besselk),
    ("Hankel1", sp.hankel1),
    ("Hankel2", sp.hankel2),
    ("Jn", sp.jn),
    ("Yn", sp.yn),
    ("Hn1", sp.hn1),
    ("Hn2", sp.hn2),
    ("Airyai", sp.airyai),
    ("Airybi", sp.airybi),
    ("Airyaiprime", sp.airyaiprime),
    ("Airybiprime", sp.airybiprime),
    ("Marcumq", sp.marcumq),
    ("Multigamma", sp.multigamma),
    ("Jacobi", sp.jacobi),
    ("Gegenbauer", sp.gegenbauer),
    ("ChebyshevtRoot", sp.chebyshevt_root),
    ("ChebyshevuRoot", sp.chebyshevu_root),
    ("Legendre", sp.legendre),
    ("AssocLegendre", sp.assoc_legendre),
    ("Hermite", sp.hermite),
    ("HermiteProb", sp.hermite_prob),
    ("Laguerre", sp.laguerre),
    ("AssocLaguerre", sp.assoc_laguerre),
    ("Ynm", sp.Ynm),
    ("Znm", sp.Znm),
    ("EllipticK", sp.elliptic_k),
    ("EllipticF", sp.elliptic_f),
    ("EllipticE", sp.elliptic_e),
    ("EllipticPi", sp.elliptic_pi),
    ("Hyper", sp.hyper),
    ("Meijerg", sp.meijerg),
    ("Appellf1", sp.appellf1),
    ("SingularityFunction", sp.SingularityFunction),
    ("Mathieus", sp.mathieus),
    ("Mathieuc", sp.mathieuc),
    ("Mathieusprime", sp.mathieusprime),
    ("Mathieucprime", sp.mathieucprime),
    ("TupleArg", sp.functions.special.hyper.TupleArg),
    ("HyperRepPower1", sp.functions.special.hyper.HyperRep_power1),
    ("HyperRepPower2", sp.functions.special.hyper.HyperRep_power2),
    ("HyperRepLog1", sp.functions.special.hyper.HyperRep_log1),
    ("HyperRepAtanh", sp.functions.special.hyper.HyperRep_atanh),
    ("HyperRepAsin1", sp.functions.special.hyper.HyperRep_asin1),
    ("HyperRepAsin2", sp.functions.special.hyper.HyperRep_asin2),
    ("HyperRepSqrts1", sp.functions.special.hyper.HyperRep_sqrts1),
    ("HyperRepSqrts2", sp.functions.special.hyper.HyperRep_sqrts2),
    ("HyperRepLog2", sp.functions.special.hyper.HyperRep_log2),
    ("HyperRepCosasin", sp.functions.special.hyper.HyperRep_cosasin),
    ("HyperRepSinasin", sp.functions.special.hyper.HyperRep_sinasin),
    ("Erfs", sp.functions.special.error_functions._erfs),
    ("Eis", sp.functions.special.error_functions._eis),
    ("BesseliScaled", sp.functions.special.bessel._besseli),
    ("BesselkScaled", sp.functions.special.bessel._besselk),
    ("Poly", sp.Poly),
    ("PurePoly", sp.PurePoly),
    # Matrices. `Transpose` and `Adjoint` are the functions above.
    ("ImmutableDenseMatrix", sp.ImmutableDenseMatrix),
    ("ImmutableSparseMatrix", sp.ImmutableSparseMatrix),
    ("MatrixSymbol", mex.matexpr.MatrixSymbol),
    ("MatrixElement", mex.matexpr.MatrixElement),
    ("MatAdd", mex.MatAdd),
    ("MatMul", mex.MatMul),
    ("MatPow", mex.MatPow),
    ("MatTranspose", mex.transpose.Transpose),
    ("MatAdjoint", mex.Adjoint),
    ("MatInverse", mex.Inverse),
    ("MatTrace", mex.Trace),
    ("MatDeterminant", mex.Determinant),
    ("MatPermanent", mex.Permanent),
    ("Identity", mex.Identity),
    ("GenericIdentity", mex.special.GenericIdentity),
    ("ZeroMatrix", mex.ZeroMatrix),
    ("GenericZeroMatrix", mex.special.GenericZeroMatrix),
    ("OneMatrix", mex.OneMatrix),
    ("HadamardProduct", mex.HadamardProduct),
    ("HadamardPower", mex.HadamardPower),
    ("KroneckerProduct", mex.KroneckerProduct),
    ("BlockMatrix", mex.BlockMatrix),
    ("BlockDiagMatrix", mex.BlockDiagMatrix),
    ("DiagonalMatrix", mex.DiagonalMatrix),
    ("DiagonalOf", mex.DiagonalOf),
    ("DiagMatrix", mex.DiagMatrix),
    ("MatrixSlice", mex.MatrixSlice),
    ("FunctionMatrix", mex.FunctionMatrix),
    ("PermutationMatrix", mex.PermutationMatrix),
    ("MatrixPermute", mex.MatrixPermute),
    ("MatrixSet", mex.MatrixSet),
    ("CompanionMatrix", mex.CompanionMatrix),
    ("DotProduct", mex.DotProduct),
    ("ElementwiseApplyFunction", mex.applyfunc.ElementwiseApplyFunction),
    ("DFT", mex.fourier.DFT),
    ("IDFT", mex.fourier.IDFT),
] + [(_n, getattr(mex.factorizations, _n)) for _n in (
    "Factorization", "LofLU", "UofLU", "LofCholesky", "UofCholesky", "QofQR", "RofQR",
    "EigenVectors", "EigenValues", "UofSVD", "SofSVD", "VofSVD")]


def bare_name(cls, area):
    """Whether the test encodings (oracle/suite/codec.py) write the class
    without its module: `from sympy import *` gives it, or it is a singleton
    of the core."""
    return (exprenc._NS.get(cls.__name__) is cls or isinstance(cls, Singleton) and not area
            or cls in (sp.core.function.AppliedUndef, sp.core.symbol.Str))


# Abstract classes code asks `isinstance` about. Each class row gets a bit
# for every one of these in its MRO.
TAGS = [
    ("Basic", sp.Basic),
    ("Atom", sp.Atom),
    ("Expr", sp.Expr),
    ("AtomicExpr", sp.AtomicExpr),
    ("Number", numbers.Number),
    ("Rational", numbers.Rational),
    ("Integer", numbers.Integer),
    ("NumberSymbol", numbers.NumberSymbol),
    ("Symbol", sp.Symbol),
    ("AssocOp", sp.core.operations.AssocOp),
    ("Application", sp.core.function.Application),
    ("Function", sp.Function),
    ("AppliedUndef", sp.core.function.AppliedUndef),
    ("ExpBase", sp.functions.elementary.exponential.ExpBase),
    ("TrigonometricFunction", sp.functions.elementary.trigonometric.TrigonometricFunction),
    ("InverseTrigonometricFunction", sp.functions.elementary.trigonometric.InverseTrigonometricFunction),
    ("HyperbolicFunction", sp.functions.elementary.hyperbolic.HyperbolicFunction),
    ("MinMaxBase", sp.functions.elementary.miscellaneous.MinMaxBase),
    ("LatticeOp", sp.core.operations.LatticeOp),
    ("Boolean", sp.logic.boolalg.Boolean),
    ("BooleanAtom", sp.logic.boolalg.BooleanAtom),
    ("Relational", sp.core.relational.Relational),
    ("Set", sp.Set),
    ("ExprWithLimits", sp.concrete.expr_with_limits.ExprWithLimits),
    ("RoundFunction", sp.functions.elementary.integers.RoundFunction),
    ("CombinatorialFunction", sp.functions.combinatorial.factorials.CombinatorialFunction),
    ("ReciprocalTrigonometricFunction", sp.functions.elementary.trigonometric.ReciprocalTrigonometricFunction),
    ("BooleanFunction", sp.logic.boolalg.BooleanFunction),
    ("SeqBase", sequences.SeqBase),
    ("SeriesBase", series_class.SeriesBase),
    ("Predicate", sp.assumptions.assume.Predicate),
    ("AppliedPredicate", sp.assumptions.assume.AppliedPredicate),
    ("MatrixExpr", mex.MatrixExpr),
]

# The classes above, before the areas add theirs.
CORE_CLASSES = list(CLASSES)

# The areas' own lists.
for _file in sorted((pathlib.Path(__file__).parent / "core_classes").glob("*.py")):
    _area = runpy.run_path(str(_file))
    CLASSES += _area["CLASSES"]
    TAGS += _area["TAGS"]
assert len({n for n, _ in CLASSES}) == len(CLASSES), "two ClassId variants of one name"
assert len({c for _, c in CLASSES}) == len(CLASSES), "a class listed twice"
assert len({n for n, _ in TAGS}) == len(TAGS), "two tags of one name"
assert len(TAGS) <= 128, "tags are bits of a u128"

# SymPy's facts plus `polar`, which has a property but no inference rules.
FACTS = sorted(_assume_defined)
FIDX = {f: i for i, f in enumerate(FACTS)}


# Basic's class-level `is_Foo` flags (`is_Add`, `is_Number`, ...).
FLAGS = sorted(k for k, v in vars(sp.Basic).items()
               if k.startswith("is_") and isinstance(v, bool) and k not in ("is_number", "is_symbol"))


def mask(facts):
    m = 0
    for f in facts:
        m |= 1 << FIDX[f]
    return m


def camel(fact):
    return "".join(p.capitalize() for p in fact.split("_"))


_FLAGS_AND_FACTS = {*FLAGS, *("is_" + f for f in FACTS), "default_assumptions"}

NAMESPACE = {}
exec("from sympy import *", NAMESPACE)

# Methods whose defining class the Rust port dispatches on, so that a
# class overriding one we have not ported raises NotPortedYet instead of
# silently getting the default.
METHODS = [
    "_eval_power", "as_base_exp", "as_numer_denom", "as_coeff_Mul",
    "as_coeff_Add", "as_coeff_mul", "as_coeff_add", "could_extract_minus_sign",
    "__neg__", "_eval_evalf", "as_real_imag", "_eval_expand_power_base",
    "_eval_expand_power_exp", "_eval_expand_mul", "_eval_expand_multinomial",
    "_eval_subs", "sort_key", "_hashable_content", "class_key",
    "as_content_primitive", "as_powers_dict", "primitive", "_eval_conjugate",
    "_eval_is_meromorphic", "_eval_derivative", "extract_multiplicatively",
    "_eval_Abs", "_eval_Mod", "_eval_nseries", "_eval_as_leading_term",
    "_eval_rewrite", "_eval_simplify", "_eval_is_polynomial",
    "_eval_is_rational_function", "_to_mpmath", "_as_mpf_val", "__abs__",
    "__mul__", "__add__", "__pow__", "__truediv__", "__mod__", "__floordiv__",
    "__eq__", "__hash__", "__lt__", "__gt__", "__le__", "__ge__", "__bool__",
    "_eval_Eq", "is_comparable", "is_number", "free_symbols", "args",
    "func", "__new__", "eval", "fdiff", "_eval_is_ge", "__len__",
    "_eval_is_extended_real", "__and__", "__rand__", "__or__", "__ror__",
    "__xor__", "__rxor__", "__invert__", "__rshift__", "__rrshift__",
    "__lshift__", "__rlshift__", "to_nnf", "binary_symbols", "canonical",
    "negated", "to_anf",
]


def lines():
    out = ["// @generated by oracle/gen_core_tables.py from SymPy 1.14.0. Do not edit.", ""]
    out.append("use crate::facts::Fact;")
    out.append("use crate::names::{Pool, Span};")
    out.append("")

    # --- facts ---
    out.append(f"pub const NUM_FACTS: usize = {len(FACTS)};")
    out.append("")
    out.append("pub static FACT_NAMES: [&str; NUM_FACTS] = [")
    out.extend(f'    "{f}",' for f in FACTS)
    out.append("];")
    out.append("")
    out.append("/// Every fact, in `FACT_NAMES` order (sorted, as SymPy's `defined_facts`).")
    out.append("pub static ALL_FACTS: [Fact; NUM_FACTS] = [")
    out.extend(f"    Fact::{camel(f)}," for f in FACTS)
    out.append("];")
    out.append("")
    out.append("macro_rules! define_facts {")
    out.append("    () => {")
    out.append("        /// An assumption fact (`is_<name>`).")
    out.append("        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]")
    out.append("        #[repr(u8)]")
    out.append("        pub enum Fact {")
    out.extend(f"            {camel(f)} = {i}," for i, f in enumerate(FACTS))
    out.append("        }")
    out.append("    };")
    out.append("}")
    out.append("pub(crate) use define_facts;")
    out.append("")

    # full_implications[(fact, value)] -> (true mask, false mask)
    out.append("/// `full_implications[fact, value]` as (facts implied true, facts implied false),")
    out.append("/// indexed by `2 * fact + value`.")
    out.append("pub(crate) static FULL_IMPLICATIONS: [(u64, u64); 2 * NUM_FACTS] = [")
    for f in FACTS:
        for v in (False, True):
            imp = _assume_rules.full_implications.get((f, v), ())
            t = mask(k for k, vv in imp if vv)
            fl = mask(k for k, vv in imp if not vv)
            out.append(f"    ({t:#x}, {fl:#x}), // {f} = {v}")
    out.append("];")
    out.append("")

    out.append("/// `beta_rules` in SymPy's order: (facts required true, facts required false,")
    out.append("/// implied fact, implied value).")
    out.append(f"pub(crate) static BETA_RULES: [(u64, u64, Fact, bool); {len(_assume_rules.beta_rules)}] = [")
    for cond, (f, v) in _assume_rules.beta_rules:
        t = mask(k for k, vv in cond if vv)
        fl = mask(k for k, vv in cond if not vv)
        out.append(f"    ({t:#x}, {fl:#x}, Fact::{camel(f)}, {'true' if v else 'false'}),")
    out.append("];")
    out.append("")

    out.append("/// `beta_triggers[fact, value]`, indexed by `2 * fact + value`, sorted.")
    out.append("pub(crate) static BETA_TRIGGERS: [&[u16]; 2 * NUM_FACTS] = [")
    for f in FACTS:
        for v in (False, True):
            trig = sorted(_assume_rules.beta_triggers.get((f, v), []))
            out.append(f"    &{trig!r}, // {f} = {v}")
    out.append("];")
    out.append("")

    out.append("/// `prereq[fact]` as a mask. SymPy iterates this set in hash order and then")
    out.append("/// shuffles it; rsympy visits it in fact order (see `assume::ask`).")
    out.append("pub(crate) static PREREQ: [u64; NUM_FACTS] = [")
    for f in FACTS:
        out.append(f"    {mask(_assume_rules.prereq.get(f, ())):#x}, // {f}")
    out.append("];")
    out.append("")

    # --- tags ---
    out.append("/// Abstract SymPy classes that code tests with `isinstance`.")
    out.append("#[derive(Clone, Copy, Debug, PartialEq, Eq)]")
    out.append("#[repr(u8)]")
    out.append("pub enum Tag {")
    out.extend(f"    {name} = {i}," for i, (name, _) in enumerate(TAGS))
    out.append("}")
    out.append("")

    # --- classes ---
    out.append("/// The SymPy classes rsympy models.")
    out.append("#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]")
    out.append("#[repr(u16)]")
    out.append("pub enum ClassId {")
    out.extend(f"    {name} = {i}," for i, (name, _) in enumerate(CLASSES))
    out.append("}")
    out.append("")
    out.append(f"pub(crate) const NUM_CLASSES: usize = {len(CLASSES)};")
    out.append("")
    # (one table and one function: a derived `Debug` is copied, with its tables,
    # into every part of the program that writes a class)
    out.append("impl std::fmt::Debug for ClassId {")
    out.append("    #[inline(never)]")
    out.append("    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {")
    out.append("        f.write_str(CLASS_IDS[*self as usize])")
    out.append("    }")
    out.append("}")
    out.append("")
    out.append("/// The name of every `ClassId`, indexed by its value.")
    out.append("static CLASS_IDS: [&str; NUM_CLASSES] = [")
    out.extend(f'    "{name}",' for name, _ in CLASSES)
    out.append("];")
    out.append("")
    out.append("/// Every `ClassId`, indexed by its value.")
    out.append("pub(crate) static ALL_CLASSES: [ClassId; NUM_CLASSES] = [")
    out.extend(f"    ClassId::{name}," for name, _ in CLASSES)
    out.append("];")
    out.append("")
    out.append("pub(crate) static ORDERING_OF_CLASSES: &[&str] = &[")
    out.extend(f'    "{n}",' for n in basic.ordering_of_classes)
    out.append("];")
    out.append("")

    out.append("/// Methods whose defining class rsympy dispatches on (see")
    out.append("/// `ClassInfo::method_owners`).")
    out.append("#[allow(non_camel_case_types)]")
    out.append("#[derive(Clone, Copy, Debug, PartialEq, Eq)]")
    out.append("#[repr(u8)]")
    out.append("pub enum Method {")
    out.extend(f"    {method_variant(m)} = {i}," for i, m in enumerate(METHODS))
    out.append("}")
    out.append("")
    out.append(f"pub(crate) const NUM_METHODS: usize = {len(METHODS)};")
    out.append("")
    out.append("/// Basic's class-level `is_Foo` flags.")
    out.append("#[allow(non_camel_case_types)]")
    out.append("#[derive(Clone, Copy, Debug, PartialEq, Eq)]")
    out.append("#[repr(u8)]")
    out.append("pub enum Flag {")
    out.extend(f"    {name[3:]} = {i}," for i, name in enumerate(FLAGS))
    out.append("}")
    out.append("")
    out.append("pub(crate) struct ClassInfo {")
    out.append("    /// `cls.__name__`.")
    out.append("    pub name: &'static str,")
    out.append("    /// `cls.__module__ + '.' + cls.__qualname__`.")
    out.append("    pub path: &'static str,")
    out.append("    /// The SymPy classes in `cls.__mro__`, by path, itself first.")
    out.append("    pub(crate) mro: Span,")
    out.append("    /// Whether an area (oracle/core_classes/*.py) lists the class.")
    out.append("    pub area: bool,")
    out.append("    /// For a class of an area: what it does not have from Basic, Expr and")
    out.append("    /// their like, sorted. The core cannot answer for these names.")
    out.append("    pub(crate) own: Span,")
    out.append("    /// Whether `from sympy import *` gives this class by its name.")
    out.append("    pub in_namespace: bool,")
    out.append("    /// `cls.class_key()[:2]` (the third entry is the name).")
    out.append("    pub class_key: (i32, i32),")
    out.append("    /// Bit `Tag as u8` is set when the class is a subclass of that tag.")
    out.append("    pub tags: u128,")
    out.append("    /// Bit `Flag as u8` is set when `cls.is_<Flag>` is true.")
    out.append("    pub flags: u64,")
    out.append("    /// `cls.is_number` when it is a plain class attribute (`None`: the")
    out.append("    /// `Expr.is_number` property, true when all args are numbers).")
    out.append("    pub is_number: Option<bool>,")
    out.append("    /// `cls.is_symbol`.")
    out.append("    pub is_symbol: bool,")
    out.append("    /// `default_assumptions`: facts it knows, which of those are true, and")
    out.append("    /// facts stored as `None` (a class attribute `is_foo = None`).")
    out.append("    pub default_known: u64,")
    out.append("    pub default_true: u64,")
    out.append("    pub default_none: u64,")
    out.append("    /// Facts with an `_eval_is_*` handler in `_prop_handler`.")
    out.append("    pub handlers: u64,")
    out.append("    /// For each handled fact its number, then the SymPy method that")
    out.append("    /// handles it.")
    out.append("    pub(crate) handler_owners: Span,")
    out.append("    /// For each [`Method`], the class that defines it for this class")
    out.append("    /// (`cls.__mro__`'s first class with it in `__dict__`), or \"\" if none.")
    out.append("    pub(crate) method_owners: [u16; NUM_METHODS],")
    out.append("}")
    out.append("")
    out.append("pub(crate) static CLASSES: [ClassInfo; NUM_CLASSES] = [")
    pool = Pool([""])
    for name, cls in CLASSES:
        da = cls.default_assumptions
        known = mask(k for k, v in da.items() if v is not None)
        true = mask(k for k, v in da.items() if v)
        none = mask(k for k, v in da.items() if v is None)
        handled = sorted(cls._prop_handler.items())
        owners = [n for k, fn in handled for n in (FACTS.index(k), pool.name(fn.__qualname__))]
        tags = 0
        for i, (_, t) in enumerate(TAGS):
            if issubclass(cls, t):
                tags |= 1 << i
        ck = cls.class_key()
        flags = 0
        for i, f in enumerate(FLAGS):
            if getattr(cls, f) is True:
                flags |= 1 << i
        num = None
        for klass in cls.__mro__:
            if "is_number" in vars(klass):
                v = vars(klass)["is_number"]
                num = v if isinstance(v, bool) else None
                break
        out.append(f"    // {cls.__module__}.{cls.__qualname__}")
        out.append("    ClassInfo {")
        out.append(f'        name: "{cls.__name__}",')
        out.append(f'        path: "{cls.__module__}.{cls.__qualname__}",')
        mro = [f"{c.__module__}.{c.__qualname__}" for c in cls.__mro__
               if c.__module__.split(".")[0] == "sympy"]
        out.append(f"        mro: {pool.texts(mro)},")
        area = (name, cls) not in CORE_CLASSES
        own = own_names(cls) if area else []
        out.append(f"        area: {str(area).lower()},")
        out.append(f"        own: {pool.texts(own)},")
        out.append(f"        in_namespace: {str(bare_name(cls, area)).lower()},")
        out.append(f"        class_key: ({ck[0]}, {ck[1]}),")
        out.append(f"        tags: {tags:#x},")
        out.append(f"        flags: {flags:#x},")
        out.append(f"        is_number: {'None' if num is None else 'Some(' + str(num).lower() + ')'},")
        out.append(f"        is_symbol: {str(bool(getattr(cls, 'is_symbol', False))).lower()},")
        out.append(f"        default_known: {known:#x},")
        out.append(f"        default_true: {true:#x},")
        out.append(f"        default_none: {none:#x},")
        out.append(f"        handlers: {mask(k for k, _ in handled):#x},")
        out.append(f"        handler_owners: {pool.span(owners)},")
        mowners = ", ".join(str(pool.name(method_owner(cls, m))) for m in METHODS)
        out.append(f"        method_owners: [{mowners}],")
        out.append("    },")
    out.append("];")
    out.append("")
    out.extend(pool.rust())
    return out


def method_variant(m):
    """`as_coeff_add` -> `AsCoeffAdd`; a word SymPy capitalizes keeps its
    underscore, so `as_coeff_Add` -> `AsCoeff_Add` stays distinct."""
    return "".join("_" + w if w[:1].isupper() and i else w[:1].upper() + w[1:]
                   for i, w in enumerate(m.strip("_").split("_")))


COMMON = {"Basic", "Expr", "AtomicExpr", "Atom", "EvalfMixin", "Printable", "Boolean", "object"}
PYTHON = {"__module__", "__doc__", "__slots__", "__dict__", "__weakref__", "__firstlineno__",
          "__static_attributes__", "__new__", "__init__", "__hash__", "__orig_bases__",
          "__annotations__", "__parameters__", "__class_getitem__"}


# Classes of an area that the core treats like its own matrix expressions.
MATRIX_NODES = {"MatrixSolve"}


def own_names(cls):
    """The names of `cls` that a class other than Basic, Expr, ... defines."""
    found = {}
    computed = set()
    for klass in reversed(cls.__mro__):
        for m, v in vars(klass).items():
            # (`is_foo` are facts and flags, which are in the tables, unless
            # the class writes the property itself)
            if m in _FLAGS_AND_FACTS and not (
                    isinstance(v, property) and v.fget.__name__ == m):
                continue
            # (`Application.func` is the class, as `Basic.func`)
            found[m] = (
                klass.__name__ not in COMMON
                and (klass.__name__, m) != ("Application", "func")
                and not (klass.__name__ == "MatrixExpr" and cls.__name__ in MATRIX_NODES))
    return sorted(m for m, own in found.items() if own and m not in PYTHON)


def method_owner(cls, m):
    for klass in cls.__mro__:
        if m in vars(klass):
            return klass.__qualname__
    return ""


if __name__ == "__main__":
    OUT.write_text("\n".join(lines()))
    # Format like the rest of the crate, so `cargo fmt` leaves it alone.
    subprocess.run(["rustfmt", "--edition", "2024", str(OUT)], check=True)
    print(f"wrote {OUT}")
