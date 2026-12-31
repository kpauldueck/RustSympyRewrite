#: sympy.assumptions.ask
from sympy.utilities.decorator import memoize_property as memoize_property
class AssumptionKeys:

    @memoize_property
    def hermitian(self):
        from sympy.assumptions.handlers.sets import HermitianPredicate
        return HermitianPredicate()

    @memoize_property
    def antihermitian(self):
        from sympy.assumptions.handlers.sets import AntihermitianPredicate
        return AntihermitianPredicate()

    @memoize_property
    def real(self):
        from sympy.assumptions.handlers.sets import RealPredicate
        return RealPredicate()

    @memoize_property
    def extended_real(self):
        from sympy.assumptions.handlers.sets import ExtendedRealPredicate
        return ExtendedRealPredicate()

    @memoize_property
    def imaginary(self):
        from sympy.assumptions.handlers.sets import ImaginaryPredicate
        return ImaginaryPredicate()

    @memoize_property
    def complex(self):
        from sympy.assumptions.handlers.sets import ComplexPredicate
        return ComplexPredicate()

    @memoize_property
    def algebraic(self):
        from sympy.assumptions.handlers.sets import AlgebraicPredicate
        return AlgebraicPredicate()

    @memoize_property
    def transcendental(self):
        from sympy.assumptions.predicates.sets import TranscendentalPredicate
        return TranscendentalPredicate()

    @memoize_property
    def integer(self):
        from sympy.assumptions.handlers.sets import IntegerPredicate
        return IntegerPredicate()

    @memoize_property
    def noninteger(self):
        from sympy.assumptions.predicates.sets import NonIntegerPredicate
        return NonIntegerPredicate()

    @memoize_property
    def rational(self):
        from sympy.assumptions.handlers.sets import RationalPredicate
        return RationalPredicate()

    @memoize_property
    def irrational(self):
        from sympy.assumptions.handlers.sets import IrrationalPredicate
        return IrrationalPredicate()

    @memoize_property
    def finite(self):
        from sympy.assumptions.handlers.calculus import FinitePredicate
        return FinitePredicate()

    @memoize_property
    def infinite(self):
        from sympy.assumptions.handlers.calculus import InfinitePredicate
        return InfinitePredicate()

    @memoize_property
    def positive_infinite(self):
        from sympy.assumptions.handlers.calculus import PositiveInfinitePredicate
        return PositiveInfinitePredicate()

    @memoize_property
    def negative_infinite(self):
        from sympy.assumptions.handlers.calculus import NegativeInfinitePredicate
        return NegativeInfinitePredicate()

    @memoize_property
    def positive(self):
        from sympy.assumptions.handlers.order import PositivePredicate
        return PositivePredicate()

    @memoize_property
    def negative(self):
        from sympy.assumptions.handlers.order import NegativePredicate
        return NegativePredicate()

    @memoize_property
    def zero(self):
        from sympy.assumptions.handlers.order import ZeroPredicate
        return ZeroPredicate()

    @memoize_property
    def extended_positive(self):
        from sympy.assumptions.handlers.order import ExtendedPositivePredicate
        return ExtendedPositivePredicate()

    @memoize_property
    def extended_negative(self):
        from sympy.assumptions.handlers.order import ExtendedNegativePredicate
        return ExtendedNegativePredicate()

    @memoize_property
    def nonzero(self):
        from sympy.assumptions.handlers.order import NonZeroPredicate
        return NonZeroPredicate()

    @memoize_property
    def nonpositive(self):
        from sympy.assumptions.handlers.order import NonPositivePredicate
        return NonPositivePredicate()

    @memoize_property
    def nonnegative(self):
        from sympy.assumptions.handlers.order import NonNegativePredicate
        return NonNegativePredicate()

    @memoize_property
    def extended_nonzero(self):
        from sympy.assumptions.handlers.order import ExtendedNonZeroPredicate
        return ExtendedNonZeroPredicate()

    @memoize_property
    def extended_nonpositive(self):
        from sympy.assumptions.handlers.order import ExtendedNonPositivePredicate
        return ExtendedNonPositivePredicate()

    @memoize_property
    def extended_nonnegative(self):
        from sympy.assumptions.handlers.order import ExtendedNonNegativePredicate
        return ExtendedNonNegativePredicate()

    @memoize_property
    def even(self):
        from sympy.assumptions.handlers.ntheory import EvenPredicate
        return EvenPredicate()

    @memoize_property
    def odd(self):
        from sympy.assumptions.handlers.ntheory import OddPredicate
        return OddPredicate()

    @memoize_property
    def prime(self):
        from sympy.assumptions.handlers.ntheory import PrimePredicate
        return PrimePredicate()

    @memoize_property
    def composite(self):
        from sympy.assumptions.handlers.ntheory import CompositePredicate
        return CompositePredicate()

    @memoize_property
    def commutative(self):
        from sympy.assumptions.handlers.common import CommutativePredicate
        return CommutativePredicate()

    @memoize_property
    def is_true(self):
        from sympy.assumptions.handlers.common import IsTruePredicate
        return IsTruePredicate()

    @memoize_property
    def symmetric(self):
        from sympy.assumptions.handlers.matrices import SymmetricPredicate
        return SymmetricPredicate()

    @memoize_property
    def invertible(self):
        from sympy.assumptions.handlers.matrices import InvertiblePredicate
        return InvertiblePredicate()

    @memoize_property
    def orthogonal(self):
        from sympy.assumptions.handlers.matrices import OrthogonalPredicate
        return OrthogonalPredicate()

    @memoize_property
    def unitary(self):
        from sympy.assumptions.handlers.matrices import UnitaryPredicate
        return UnitaryPredicate()

    @memoize_property
    def positive_definite(self):
        from sympy.assumptions.handlers.matrices import PositiveDefinitePredicate
        return PositiveDefinitePredicate()

    @memoize_property
    def upper_triangular(self):
        from sympy.assumptions.handlers.matrices import UpperTriangularPredicate
        return UpperTriangularPredicate()

    @memoize_property
    def lower_triangular(self):
        from sympy.assumptions.handlers.matrices import LowerTriangularPredicate
        return LowerTriangularPredicate()

    @memoize_property
    def diagonal(self):
        from sympy.assumptions.handlers.matrices import DiagonalPredicate
        return DiagonalPredicate()

    @memoize_property
    def fullrank(self):
        from sympy.assumptions.handlers.matrices import FullRankPredicate
        return FullRankPredicate()

    @memoize_property
    def square(self):
        from sympy.assumptions.handlers.matrices import SquarePredicate
        return SquarePredicate()

    @memoize_property
    def integer_elements(self):
        from sympy.assumptions.handlers.matrices import IntegerElementsPredicate
        return IntegerElementsPredicate()

    @memoize_property
    def real_elements(self):
        from sympy.assumptions.handlers.matrices import RealElementsPredicate
        return RealElementsPredicate()

    @memoize_property
    def complex_elements(self):
        from sympy.assumptions.handlers.matrices import ComplexElementsPredicate
        return ComplexElementsPredicate()

    @memoize_property
    def singular(self):
        from sympy.assumptions.predicates.matrices import SingularPredicate
        return SingularPredicate()

    @memoize_property
    def normal(self):
        from sympy.assumptions.predicates.matrices import NormalPredicate
        return NormalPredicate()

    @memoize_property
    def triangular(self):
        from sympy.assumptions.predicates.matrices import TriangularPredicate
        return TriangularPredicate()

    @memoize_property
    def unit_triangular(self):
        from sympy.assumptions.predicates.matrices import UnitTriangularPredicate
        return UnitTriangularPredicate()

    @memoize_property
    def eq(self):
        from sympy.assumptions.relation.equality import EqualityPredicate
        return EqualityPredicate()

    @memoize_property
    def ne(self):
        from sympy.assumptions.relation.equality import UnequalityPredicate
        return UnequalityPredicate()

    @memoize_property
    def gt(self):
        from sympy.assumptions.relation.equality import StrictGreaterThanPredicate
        return StrictGreaterThanPredicate()

    @memoize_property
    def ge(self):
        from sympy.assumptions.relation.equality import GreaterThanPredicate
        return GreaterThanPredicate()

    @memoize_property
    def lt(self):
        from sympy.assumptions.relation.equality import StrictLessThanPredicate
        return StrictLessThanPredicate()

    @memoize_property
    def le(self):
        from sympy.assumptions.relation.equality import LessThanPredicate
        return LessThanPredicate()
#: sympy.assumptions.assume
from contextlib import contextmanager as contextmanager
from sympy.assumptions.assume import global_assumptions
from sympy.utilities.iterables import is_sequence as is_sequence
from sympy.utilities.exceptions import sympy_deprecation_warning as sympy_deprecation_warning
@contextmanager
def assuming(*assumptions):
    old_global_assumptions = global_assumptions.copy()
    global_assumptions.update(assumptions)
    try:
        yield
    finally:
        global_assumptions.clear()
        global_assumptions.update(old_global_assumptions)
def Predicate__cls__register_many(cls, *types, **kwargs):

    def _(func):
        for t in types:
            if not is_sequence(t):
                t = (t,)
            cls.register(*t, **kwargs)(func)
    return _
def UndefinedPredicate__add_handler(self, handler):
    sympy_deprecation_warning('\n            The AskHandler system is deprecated. Predicate.add_handler()\n            should be replaced with the multipledispatch handler of Predicate.\n            ', deprecated_since_version='1.8', active_deprecations_target='deprecated-askhandler')
    self.handlers.append(handler)
def UndefinedPredicate__remove_handler(self, handler):
    sympy_deprecation_warning('\n            The AskHandler system is deprecated. Predicate.remove_handler()\n            should be replaced with the multipledispatch handler of Predicate.\n            ', deprecated_since_version='1.8', active_deprecations_target='deprecated-askhandler')
    self.handlers.remove(handler)
#: sympy.assumptions.cnf
from sympy.assumptions.cnf import EncodedCNF
from sympy.assumptions.cnf import S
def CNF__add_clauses(self, clauses):
    self.clauses |= clauses
def EncodedCNF__copy(self):
    new_data = [set(clause) for clause in self.data]
    return EncodedCNF(new_data, dict(self.encoding))
def EncodedCNF__encode(self, clause):
    return {self.encode_arg(arg) if not arg.lit == S.false else 0 for arg in clause}
def EncodedCNF__encode_arg(self, arg):
    literal = arg.lit
    value = self.encoding.get(literal, None)
    if value is None:
        n = len(self._symbols)
        self._symbols.append(literal)
        value = self.encoding[literal] = n + 1
    if arg.is_Not:
        return -value
    else:
        return value
#: sympy.assumptions.handlers.common
from sympy.core.numbers import NaN as NaN
from sympy.assumptions.ask import ask as ask
from sympy.core.logic import fuzzy_and as fuzzy_and
from sympy.core.logic import fuzzy_or as fuzzy_or
from sympy.utilities.exceptions import sympy_deprecation_warning as sympy_deprecation_warning
class AskHandler:

    def __new__(cls, *args, **kwargs):
        sympy_deprecation_warning('\n            The AskHandler system is deprecated. The AskHandler class should\n            be replaced with the multipledispatch handler of Predicate\n            ', deprecated_since_version='1.8', active_deprecations_target='deprecated-askhandler')
        return super().__new__(cls, *args, **kwargs)
class CommonHandler(AskHandler):

    @staticmethod
    def AlwaysTrue(expr, assumptions):
        return True

    @staticmethod
    def AlwaysFalse(expr, assumptions):
        return False

    @staticmethod
    def AlwaysNone(expr, assumptions):
        return None
    NaN = AlwaysFalse
def ask_all(*queries, assumptions):
    return fuzzy_and((ask(query, assumptions) for query in queries))
def ask_any(*queries, assumptions):
    return fuzzy_or((ask(query, assumptions) for query in queries))
#: sympy.assumptions.handlers.matrices
from sympy.assumptions.ask import ask as ask
def BM_elements(predicate, expr, assumptions):
    return all((ask(predicate(b), assumptions) for b in expr.blocks))
def MS_elements(predicate, expr, assumptions):
    return ask(predicate(expr.parent), assumptions)
#: sympy.assumptions.lra_satask
from sympy.logic.algorithms.lra_theory import ALLOWED_PRED
from sympy.assumptions.assume import AppliedPredicate as AppliedPredicate
from sympy.assumptions.cnf import EncodedCNF as EncodedCNF
from sympy.matrices.kind import MatrixKind as MatrixKind
from sympy.assumptions.lra_satask import NumberKind
from sympy.assumptions.lra_satask import Q
from sympy.assumptions.lra_satask import S
from sympy.logic.algorithms.lra_theory import UnhandledInput as UnhandledInput
from sympy.assumptions.lra_satask import extract_pred_from_old_assum
from sympy.logic.inference import satisfiable as satisfiable
WHITE_LIST = ALLOWED_PRED | {Q.positive, Q.negative, Q.zero, Q.nonzero, Q.nonpositive, Q.nonnegative, Q.extended_positive, Q.extended_negative, Q.extended_nonpositive, Q.extended_negative, Q.extended_nonzero, Q.negative_infinite, Q.positive_infinite}
def check_satisfiability(prop, _prop, factbase):
    sat_true = factbase.copy()
    sat_false = factbase.copy()
    sat_true.add_from_cnf(prop)
    sat_false.add_from_cnf(_prop)
    all_pred, all_exprs = get_all_pred_and_expr_from_enc_cnf(sat_true)
    for pred in all_pred:
        if pred.function not in WHITE_LIST and pred.function != Q.ne:
            raise UnhandledInput(f'LRASolver: {pred} is an unhandled predicate')
    for expr in all_exprs:
        if expr.kind == MatrixKind(NumberKind):
            raise UnhandledInput(f'LRASolver: {expr} is of MatrixKind')
        if expr == S.NaN:
            raise UnhandledInput('LRASolver: nan')
    for assm in extract_pred_from_old_assum(all_exprs):
        n = len(sat_true.encoding)
        if assm not in sat_true.encoding:
            sat_true.encoding[assm] = n + 1
        sat_true.data.append([sat_true.encoding[assm]])
        n = len(sat_false.encoding)
        if assm not in sat_false.encoding:
            sat_false.encoding[assm] = n + 1
        sat_false.data.append([sat_false.encoding[assm]])
    sat_true = _preprocess(sat_true)
    sat_false = _preprocess(sat_false)
    can_be_true = satisfiable(sat_true, use_lra_theory=True) is not False
    can_be_false = satisfiable(sat_false, use_lra_theory=True) is not False
    if can_be_true and can_be_false:
        return None
    if can_be_true and (not can_be_false):
        return True
    if not can_be_true and can_be_false:
        return False
    if not can_be_true and (not can_be_false):
        raise ValueError('Inconsistent assumptions')
def _preprocess(enc_cnf):
    enc_cnf = enc_cnf.copy()
    cur_enc = 1
    rev_encoding = {value: key for key, value in enc_cnf.encoding.items()}
    new_encoding = {}
    new_data = []
    for clause in enc_cnf.data:
        new_clause = []
        for lit in clause:
            if lit == 0:
                new_clause.append(lit)
                new_encoding[lit] = False
                continue
            prop = rev_encoding[abs(lit)]
            negated = lit < 0
            sign = (lit > 0) - (lit < 0)
            prop = _pred_to_binrel(prop)
            if not isinstance(prop, AppliedPredicate):
                if prop not in new_encoding:
                    new_encoding[prop] = cur_enc
                    cur_enc += 1
                lit = new_encoding[prop]
                new_clause.append(sign * lit)
                continue
            if negated and prop.function == Q.eq:
                negated = False
                prop = Q.ne(*prop.arguments)
            if prop.function == Q.ne:
                arg1, arg2 = prop.arguments
                if negated:
                    new_prop = Q.eq(arg1, arg2)
                    if new_prop not in new_encoding:
                        new_encoding[new_prop] = cur_enc
                        cur_enc += 1
                    new_enc = new_encoding[new_prop]
                    new_clause.append(new_enc)
                    continue
                else:
                    new_props = (Q.gt(arg1, arg2), Q.lt(arg1, arg2))
                    for new_prop in new_props:
                        if new_prop not in new_encoding:
                            new_encoding[new_prop] = cur_enc
                            cur_enc += 1
                        new_enc = new_encoding[new_prop]
                        new_clause.append(new_enc)
                    continue
            if prop.function == Q.eq and negated:
                assert False
            if prop not in new_encoding:
                new_encoding[prop] = cur_enc
                cur_enc += 1
            new_clause.append(new_encoding[prop] * sign)
        new_data.append(new_clause)
    assert len(new_encoding) >= cur_enc - 1
    enc_cnf = EncodedCNF(new_data, new_encoding)
    return enc_cnf
def _pred_to_binrel(pred):
    if not isinstance(pred, AppliedPredicate):
        return pred
    if pred.function in pred_to_pos_neg_zero:
        f = pred_to_pos_neg_zero[pred.function]
        if f is False:
            return False
        pred = f(pred.arguments[0])
    if pred.function == Q.positive:
        pred = Q.gt(pred.arguments[0], 0)
    elif pred.function == Q.negative:
        pred = Q.lt(pred.arguments[0], 0)
    elif pred.function == Q.zero:
        pred = Q.eq(pred.arguments[0], 0)
    elif pred.function == Q.nonpositive:
        pred = Q.le(pred.arguments[0], 0)
    elif pred.function == Q.nonnegative:
        pred = Q.ge(pred.arguments[0], 0)
    elif pred.function == Q.nonzero:
        pred = Q.ne(pred.arguments[0], 0)
    return pred
pred_to_pos_neg_zero = {Q.extended_positive: Q.positive, Q.extended_negative: Q.negative, Q.extended_nonpositive: Q.nonpositive, Q.extended_negative: Q.negative, Q.extended_nonzero: Q.nonzero, Q.negative_infinite: False, Q.positive_infinite: False}
def get_all_pred_and_expr_from_enc_cnf(enc_cnf):
    all_exprs = set()
    all_pred = set()
    for pred in enc_cnf.encoding.keys():
        if isinstance(pred, AppliedPredicate):
            all_pred.add(pred)
            all_exprs.update(pred.arguments)
    return (all_pred, all_exprs)
#: sympy.assumptions.satask
from sympy.logic.inference import satisfiable as satisfiable
def check_satisfiability(prop, _prop, factbase):
    sat_true = factbase.copy()
    sat_false = factbase.copy()
    sat_true.add_from_cnf(prop)
    sat_false.add_from_cnf(_prop)
    can_be_true = satisfiable(sat_true)
    can_be_false = satisfiable(sat_false)
    if can_be_true and can_be_false:
        return None
    if can_be_true and (not can_be_false):
        return True
    if not can_be_true and can_be_false:
        return False
    if not can_be_true and (not can_be_false):
        raise ValueError('Inconsistent assumptions')
#: sympy.assumptions.wrapper
from sympy.assumptions.wrapper import Q
from sympy.assumptions.ask import ask as ask
def make_eval_method(fact):

    def getit(self):
        pred = getattr(Q, fact)
        ret = ask(pred(self.expr), self.assumptions)
        return ret
    return getit
#: sympy.codegen.ast#rest
from sympy.codegen.ast import augassign_classes
def aug_assign(lhs, op, rhs):
    if op not in augassign_classes:
        raise ValueError('Unrecognized operator %s' % op)
    return augassign_classes[op](lhs, rhs)
#: sympy.combinatorics.coset_table
from sympy.combinatorics.coset_table import CosetTable
def CosetTable__merge(self, k, lamda, q, w=None, modified=False):
    p = self.p
    rep = self.rep
    phi = rep(k, modified=modified)
    psi = rep(lamda, modified=modified)
    if phi != psi:
        mu = min(phi, psi)
        v = max(phi, psi)
        p[v] = mu
        if modified:
            if v == phi:
                self.p_p[phi] = self.p_p[k] ** (-1) * w * self.p_p[lamda]
            else:
                self.p_p[psi] = self.p_p[lamda] ** (-1) * w ** (-1) * self.p_p[k]
        q.append(v)
def CosetTable__modified_merge(self, k, lamda, w, q):
    self.merge(k, lamda, q, w=w, modified=True)
def CosetTable__process_deductions(self, R_c_x, R_c_x_inv):
    p = self.p
    table = self.table
    while len(self.deduction_stack) > 0:
        if len(self.deduction_stack) >= CosetTable.max_stack_size:
            self.look_ahead()
            del self.deduction_stack[:]
            continue
        else:
            alpha, x = self.deduction_stack.pop()
            if p[alpha] == alpha:
                for w in R_c_x:
                    self.scan_c(alpha, w)
                    if p[alpha] < alpha:
                        break
        beta = table[alpha][self.A_dict[x]]
        if beta is not None and p[beta] == beta:
            for w in R_c_x_inv:
                self.scan_c(beta, w)
                if p[beta] < beta:
                    break
def CosetTable__process_deductions_check(self, R_c_x, R_c_x_inv):
    table = self.table
    while len(self.deduction_stack) > 0:
        alpha, x = self.deduction_stack.pop()
        if not all((self.scan_check(alpha, w) for w in R_c_x)):
            return False
        beta = table[alpha][self.A_dict[x]]
        if beta is not None:
            if not all((self.scan_check(beta, w) for w in R_c_x_inv)):
                return False
    return True
#: sympy.combinatorics.fp_groups
from sympy.combinatorics.fp_groups import FpGroup
from sympy.combinatorics.fp_groups import S
from sympy.utilities.magic import pollute as pollute
from itertools import product as product
from sympy.core.symbol import symbols as symbols
def xfp_group(fr_grp, relators=()):
    _fp_group = FpGroup(fr_grp, relators)
    return (_fp_group, _fp_group._generators)
def vfp_group(fr_grpm, relators):
    _fp_group = FpGroup(symbols, relators)
    pollute([sym.name for sym in _fp_group.symbols], _fp_group.generators)
    return _fp_group
def descendant_subgroups(S, C, R1_c_list, x, R2, N, Y):
    A_dict = C.A_dict
    A_dict_inv = C.A_dict_inv
    if C.is_complete():
        for w, alpha in product(R2, C.omega):
            if not C.scan_check(alpha, w):
                return
        S.append(C)
    else:
        for alpha, x in product(range(len(C.table)), C.A):
            if C.table[alpha][A_dict[x]] is None:
                undefined_coset, undefined_gen = (alpha, x)
                break
        reach = C.omega + [C.n]
        for beta in reach:
            if beta < N:
                if beta == C.n or C.table[beta][A_dict_inv[undefined_gen]] is None:
                    try_descendant(S, C, R1_c_list, R2, N, undefined_coset, undefined_gen, beta, Y)
def try_descendant(S, C, R1_c_list, R2, N, alpha, x, beta, Y):
    D = C.copy()
    if beta == D.n and beta < N:
        D.table.append([None] * len(D.A))
        D.p.append(beta)
    D.table[alpha][D.A_dict[x]] = beta
    D.table[beta][D.A_dict_inv[x]] = alpha
    D.deduction_stack.append((alpha, x))
    if not D.process_deductions_check(R1_c_list[D.A_dict[x]], R1_c_list[D.A_dict_inv[x]]):
        return
    for w in Y:
        if not D.scan_check(0, w):
            return
    if first_in_class(D, Y):
        descendant_subgroups(S, D, R1_c_list, x, R2, N, Y)
def first_in_class(C, Y=()):
    n = C.n
    lamda = -1
    nu = [None] * n
    mu = [None] * n
    next_alpha = False
    for alpha in range(1, n):
        for beta in range(lamda + 1):
            nu[mu[beta]] = None
        for w in Y:
            if C.table[alpha][C.A_dict[w]] != alpha:
                next_alpha = True
                break
        if next_alpha:
            next_alpha = False
            continue
        mu[0] = alpha
        nu[alpha] = 0
        lamda = 0
        for beta in range(n):
            for x in C.A:
                gamma = C.table[beta][C.A_dict[x]]
                delta = C.table[mu[beta]][C.A_dict[x]]
                if gamma is None or delta is None:
                    next_alpha = True
                    break
                if nu[delta] is None:
                    lamda += 1
                    nu[delta] = lamda
                    mu[lamda] = delta
                if nu[delta] < gamma:
                    return False
                if nu[delta] > gamma:
                    next_alpha = True
                    break
            if next_alpha:
                next_alpha = False
                break
    return True
#: sympy.combinatorics.rewritingsystem
from sympy.combinatorics.rewritingsystem_fsm import StateMachine as StateMachine
from collections import deque as deque
class RewritingSystem:

    def __init__(self, group):
        self.group = group
        self.alphabet = group.generators
        self._is_confluent = None
        self.maxeqns = 32767
        self.tidyint = 100
        self._max_exceeded = False
        self.reduction_automaton = None
        self._new_rules = {}
        self.rules = {}
        self.rules_cache = deque([], 50)
        self._init_rules()
        generators = list(self.alphabet)
        generators += [gen ** (-1) for gen in generators]
        self.reduction_automaton = StateMachine('Reduction automaton for ' + repr(self.group), generators)
        self.construct_automaton()

    def set_max(self, n):
        if n > self.maxeqns:
            self._max_exceeded = False
        self.maxeqns = n
        return

    @property
    def is_confluent(self):
        if self._is_confluent is None:
            self._is_confluent = self._check_confluence()
        return self._is_confluent

    def _init_rules(self):
        identity = self.group.free_group.identity
        for r in self.group.relators:
            self.add_rule(r, identity)
        self._remove_redundancies()
        return

    def _add_rule(self, r1, r2):
        if len(self.rules) + 1 > self.maxeqns:
            self._is_confluent = self._check_confluence()
            self._max_exceeded = True
            raise RuntimeError('Too many rules were defined.')
        self.rules[r1] = r2
        if self.reduction_automaton:
            self._new_rules[r1] = r2

    def add_rule(self, w1, w2, check=False):
        new_keys = set()
        if w1 == w2:
            return new_keys
        if w1 < w2:
            w1, w2 = (w2, w1)
        if (w1, w2) in self.rules_cache:
            return new_keys
        self.rules_cache.append((w1, w2))
        s1, s2 = (w1, w2)
        if len(s1) - len(s2) < 3:
            if s1 not in self.rules:
                new_keys.add(s1)
                if not check:
                    self._add_rule(s1, s2)
            if s2 ** (-1) > s1 ** (-1) and s2 ** (-1) not in self.rules:
                new_keys.add(s2 ** (-1))
                if not check:
                    self._add_rule(s2 ** (-1), s1 ** (-1))
        while len(s1) - len(s2) > -1:
            g = s1[len(s1) - 1]
            s1 = s1.subword(0, len(s1) - 1)
            s2 = s2 * g ** (-1)
            if len(s1) - len(s2) < 0:
                if s2 not in self.rules:
                    if not check:
                        self._add_rule(s2, s1)
                    new_keys.add(s2)
            elif len(s1) - len(s2) < 3:
                new = self.add_rule(s1, s2, check)
                new_keys.update(new)
        while len(w1) - len(w2) > -1:
            g = w1[0]
            w1 = w1.subword(1, len(w1))
            w2 = g ** (-1) * w2
            if len(w1) - len(w2) < 0:
                if w2 not in self.rules:
                    if not check:
                        self._add_rule(w2, w1)
                    new_keys.add(w2)
            elif len(w1) - len(w2) < 3:
                new = self.add_rule(w1, w2, check)
                new_keys.update(new)
        return new_keys

    def _remove_redundancies(self, changes=False):
        removed = set()
        added = set()
        rules = self.rules.copy()
        for r in rules:
            v = self.reduce(r, exclude=r)
            w = self.reduce(rules[r])
            if v != r:
                del self.rules[r]
                removed.add(r)
                if v > w:
                    added.add(v)
                    self.rules[v] = w
                elif v < w:
                    added.add(w)
                    self.rules[w] = v
            else:
                self.rules[v] = w
        if changes:
            return (removed, added)
        return

    def make_confluent(self, check=False):
        if self._max_exceeded:
            return self._is_confluent
        lhs = list(self.rules.keys())

        def _overlaps(r1, r2):
            len1 = len(r1)
            len2 = len(r2)
            result = []
            for j in range(1, len1 + len2):
                if r1.subword(len1 - j, len1 + len2 - j, strict=False) == r2.subword(j - len1, j, strict=False):
                    a = r1.subword(0, len1 - j, strict=False)
                    a = a * r2.subword(0, j - len1, strict=False)
                    b = r2.subword(j - len1, j, strict=False)
                    c = r2.subword(j, len2, strict=False)
                    c = c * r1.subword(len1 + len2 - j, len1, strict=False)
                    result.append(a * b * c)
            return result

        def _process_overlap(w, r1, r2, check):
            s = w.eliminate_word(r1, self.rules[r1])
            s = self.reduce(s)
            t = w.eliminate_word(r2, self.rules[r2])
            t = self.reduce(t)
            if s != t:
                if check:
                    return [0]
                try:
                    new_keys = self.add_rule(t, s, check)
                    return new_keys
                except RuntimeError:
                    return False
            return
        added = 0
        i = 0
        while i < len(lhs):
            r1 = lhs[i]
            i += 1
            j = 0
            while j < len(lhs):
                r2 = lhs[j]
                j += 1
                if r1 == r2:
                    continue
                overlaps = _overlaps(r1, r2)
                overlaps.extend(_overlaps(r1 ** (-1), r2))
                if not overlaps:
                    continue
                for w in overlaps:
                    new_keys = _process_overlap(w, r1, r2, check)
                    if new_keys:
                        if check:
                            return False
                        lhs.extend(new_keys)
                        added += len(new_keys)
                    elif new_keys == False:
                        return self._is_confluent
                if added > self.tidyint and (not check):
                    r, a = self._remove_redundancies(changes=True)
                    added = 0
                    if r:
                        i = min((lhs.index(s) for s in r))
                    lhs = [l for l in lhs if l not in r]
                    lhs.extend(a)
                    if r1 in r:
                        break
        self._is_confluent = True
        if not check:
            self._remove_redundancies()
        return True

    def _check_confluence(self):
        return self.make_confluent(check=True)

    def reduce(self, word, exclude=None):
        rules = {r: self.rules[r] for r in self.rules if r != exclude}
        again = True
        new = word
        while again:
            again = False
            for r in rules:
                prev = new
                if rules[r] ** (-1) > r ** (-1):
                    new = new.eliminate_word(r, rules[r], _all=True, inverse=False)
                else:
                    new = new.eliminate_word(r, rules[r], _all=True)
                if new != prev:
                    again = True
        return new

    def _compute_inverse_rules(self, rules):
        inverse_rules = {}
        for r in rules:
            rule_key_inverse = r ** (-1)
            rule_value_inverse = rules[r] ** (-1)
            if rule_value_inverse < rule_key_inverse:
                inverse_rules[rule_key_inverse] = rule_value_inverse
            else:
                inverse_rules[rule_value_inverse] = rule_key_inverse
        return inverse_rules

    def construct_automaton(self):
        self._add_to_automaton(self.rules)

    def _add_to_automaton(self, rules):
        automaton_alphabet = []
        proper_prefixes = {}
        all_rules = rules
        inverse_rules = self._compute_inverse_rules(all_rules)
        all_rules.update(inverse_rules)
        accept_states = []
        for rule in all_rules:
            automaton_alphabet += rule.letter_form_elm
            proper_prefixes[rule] = []
            letter_word_array = list(rule.letter_form_elm)
            len_letter_word_array = len(letter_word_array)
            for i in range(1, len_letter_word_array):
                letter_word_array[i] = letter_word_array[i - 1] * letter_word_array[i]
                elem = letter_word_array[i - 1]
                if elem not in self.reduction_automaton.states:
                    self.reduction_automaton.add_state(elem, state_type='a')
                    accept_states.append(elem)
            proper_prefixes[rule] = letter_word_array
            if rule in accept_states:
                self.reduction_automaton.states[rule].state_type = 'd'
                self.reduction_automaton.states[rule].rh_rule = all_rules[rule]
                accept_states.remove(rule)
            if rule not in self.reduction_automaton.states:
                self.reduction_automaton.add_state(rule, state_type='d', rh_rule=all_rules[rule])
        automaton_alphabet = set(automaton_alphabet)
        for state in self.reduction_automaton.states:
            current_state_name = state
            current_state_type = self.reduction_automaton.states[state].state_type
            if current_state_type == 's':
                for letter in automaton_alphabet:
                    if letter in self.reduction_automaton.states:
                        self.reduction_automaton.states[state].add_transition(letter, letter)
                    else:
                        self.reduction_automaton.states[state].add_transition(letter, current_state_name)
            elif current_state_type == 'a':
                for letter in automaton_alphabet:
                    _next = current_state_name * letter
                    while len(_next) and _next not in self.reduction_automaton.states:
                        _next = _next.subword(1, len(_next))
                    if not len(_next):
                        _next = 'start'
                    self.reduction_automaton.states[state].add_transition(letter, _next)
        if len(self.reduction_automaton.automaton_alphabet) != len(automaton_alphabet):
            for state in accept_states:
                current_state_name = state
                for letter in self.reduction_automaton.automaton_alphabet:
                    _next = current_state_name * letter
                    while len(_next) and _next not in self.reduction_automaton.states:
                        _next = _next.subword(1, len(_next))
                    if not len(_next):
                        _next = 'start'
                    self.reduction_automaton.states[state].add_transition(letter, _next)

    def reduce_using_automaton(self, word):
        if self._new_rules:
            self._add_to_automaton(self._new_rules)
            self._new_rules = {}
        flag = 1
        while flag:
            flag = 0
            current_state = self.reduction_automaton.states['start']
            for i, s in enumerate(word.letter_form_elm):
                next_state_name = current_state.transitions[s]
                next_state = self.reduction_automaton.states[next_state_name]
                if next_state.state_type == 'd':
                    subst = next_state.rh_rule
                    word = word.substituted_word(i - len(next_state_name) + 1, i + 1, subst)
                    flag = 1
                    break
                current_state = next_state
        return word
#: sympy.combinatorics.rewritingsystem_fsm
class State:

    def __init__(self, name, state_machine, state_type=None, rh_rule=None):
        self.name = name
        self.transitions = {}
        self.state_machine = state_machine
        self.state_type = state_type[0]
        self.rh_rule = rh_rule

    def add_transition(self, letter, state):
        self.transitions[letter] = state
class StateMachine:

    def __init__(self, name, automaton_alphabet):
        self.name = name
        self.automaton_alphabet = automaton_alphabet
        self.states = {}
        self.add_state('start', state_type='s')

    def add_state(self, state_name, state_type=None, rh_rule=None):
        new_state = State(state_name, self, state_type, rh_rule)
        self.states[state_name] = new_state

    def __repr__(self):
        return '%s' % self.name
#: sympy.core.assumptions
from sympy.core.facts import FactKB as FactKB
from sympy.core.assumptions import _ask
from sympy.core.assumptions import _load_pre_generated_assumption_rules
_assume_rules = _load_pre_generated_assumption_rules()
class StdFactKB(FactKB):

    def __init__(self, facts=None):
        super().__init__(_assume_rules)
        if not facts:
            self._generator = {}
        elif not isinstance(facts, FactKB):
            self._generator = facts.copy()
        else:
            self._generator = facts.generator
        if facts:
            self.deduce_all_facts(facts)

    def copy(self):
        return self.__class__(self)

    @property
    def generator(self):
        return self._generator.copy()
def as_property(fact):
    return 'is_%s' % fact
def make_property(fact):

    def getit(self):
        try:
            return self._assumptions[fact]
        except KeyError:
            if self._assumptions is self.default_assumptions:
                self._assumptions = self.default_assumptions.copy()
            return _ask(fact, self)
    getit.func_name = as_property(fact)
    return property(getit)
#: sympy.core.containers
from collections.abc import MutableSet as MutableSet
from collections import OrderedDict as OrderedDict
from sympy.utilities.iterables import iterable as iterable
class OrderedSet(MutableSet):

    def __init__(self, iterable=None):
        if iterable:
            self.map = OrderedDict(((item, None) for item in iterable))
        else:
            self.map = OrderedDict()

    def __len__(self):
        return len(self.map)

    def __contains__(self, key):
        return key in self.map

    def add(self, key):
        self.map[key] = None

    def discard(self, key):
        self.map.pop(key)

    def pop(self, last=True):
        return self.map.popitem(last=last)[0]

    def __iter__(self):
        yield from self.map.keys()

    def __repr__(self):
        if not self.map:
            return '%s()' % (self.__class__.__name__,)
        return '%s(%r)' % (self.__class__.__name__, list(self.map.keys()))

    def intersection(self, other):
        return self.__class__([val for val in self if val in other])

    def difference(self, other):
        return self.__class__([val for val in self if val not in other])

    def update(self, iterable):
        for val in iterable:
            self.add(val)
#: sympy.core.coreerrors
class LazyExceptionMessage:

    def __init__(self, callback):
        self.callback = callback

    def __str__(self):
        return self.callback()
#: sympy.core.evalf
from sympy.core.evalf import MINUS_INF
from sympy.core.evalf import evalf
from mpmath import mpf as mpf
from sympy.core.sympify import sympify as sympify
def evalf_symbol(x, prec, options):
    val = options['subs'][x]
    if isinstance(val, mpf):
        if not val:
            return (None, None, None, None)
        return (val._mpf_, None, prec, None)
    else:
        if '_cache' not in options:
            options['_cache'] = {}
        cache = options['_cache']
        cached, cached_prec = cache.get(x, (None, MINUS_INF))
        if cached_prec >= prec:
            return cached
        v = evalf(sympify(val), prec, options)
        cache[x] = (v, prec)
        return v
#: sympy.core.expr
class ExprBuilder:

    def __init__(self, op, args=None, validator=None, check=True):
        if not hasattr(op, '__call__'):
            raise TypeError('op {} needs to be callable'.format(op))
        self.op = op
        if args is None:
            self.args = []
        else:
            self.args = args
        self.validator = validator
        if validator is not None and check:
            self.validate()

    @staticmethod
    def _build_args(args):
        return [i.build() if isinstance(i, ExprBuilder) else i for i in args]

    def validate(self):
        if self.validator is None:
            return
        args = self._build_args(self.args)
        self.validator(*args)

    def build(self, check=True):
        args = self._build_args(self.args)
        if self.validator and check:
            self.validator(*args)
        return self.op(*args)

    def append_argument(self, arg, check=True):
        self.args.append(arg)
        if self.validator and check:
            self.validate(*self.args)

    def __getitem__(self, item):
        if item == 0:
            return self.op
        else:
            return self.args[item - 1]

    def __repr__(self):
        return str(self.build())

    def search_element(self, elem):
        for i, arg in enumerate(self.args):
            if isinstance(arg, ExprBuilder):
                ret = arg.search_index(elem)
                if ret is not None:
                    return (i,) + ret
            elif id(arg) == id(elem):
                return (i,)
        return None
#: sympy.core.facts
from sympy.core.logic import And as And
from sympy.core.facts import InconsistentAssumptions
from sympy.core.logic import Logic as Logic
from sympy.core.logic import Not as Not
from sympy.core.logic import Or as Or
class TautologyDetected(Exception):
    pass
class Prover:

    def __init__(self):
        self.proved_rules = []
        self._rules_seen = set()

    def split_alpha_beta(self):
        rules_alpha = []
        rules_beta = []
        for a, b in self.proved_rules:
            if isinstance(a, And):
                rules_beta.append((a, b))
            else:
                rules_alpha.append((a, b))
        return (rules_alpha, rules_beta)

    @property
    def rules_alpha(self):
        return self.split_alpha_beta()[0]

    @property
    def rules_beta(self):
        return self.split_alpha_beta()[1]

    def process_rule(self, a, b):
        if not a or isinstance(b, bool):
            return
        if isinstance(a, bool):
            return
        if (a, b) in self._rules_seen:
            return
        else:
            self._rules_seen.add((a, b))
        try:
            self._process_rule(a, b)
        except TautologyDetected:
            pass

    def _process_rule(self, a, b):
        if isinstance(b, And):
            sorted_bargs = sorted(b.args, key=str)
            for barg in sorted_bargs:
                self.process_rule(a, barg)
        elif isinstance(b, Or):
            sorted_bargs = sorted(b.args, key=str)
            if not isinstance(a, Logic):
                if a in sorted_bargs:
                    raise TautologyDetected(a, b, 'a -> a|c|...')
            self.process_rule(And(*[Not(barg) for barg in b.args]), Not(a))
            for bidx in range(len(sorted_bargs)):
                barg = sorted_bargs[bidx]
                brest = sorted_bargs[:bidx] + sorted_bargs[bidx + 1:]
                self.process_rule(And(a, Not(barg)), Or(*brest))
        elif isinstance(a, And):
            sorted_aargs = sorted(a.args, key=str)
            if b in sorted_aargs:
                raise TautologyDetected(a, b, 'a & b -> a')
            self.proved_rules.append((a, b))
        elif isinstance(a, Or):
            sorted_aargs = sorted(a.args, key=str)
            if b in sorted_aargs:
                raise TautologyDetected(a, b, 'a | b -> a')
            for aarg in sorted_aargs:
                self.process_rule(aarg, b)
        else:
            self.proved_rules.append((a, b))
            self.proved_rules.append((Not(b), Not(a)))
class FactKB(dict):

    def __str__(self):
        return '{\n%s}' % ',\n'.join(['\t%s: %s' % i for i in sorted(self.items())])

    def __init__(self, rules):
        self.rules = rules

    def _tell(self, k, v):
        if k in self and self[k] is not None:
            if self[k] == v:
                return False
            else:
                raise InconsistentAssumptions(self, k, v)
        else:
            self[k] = v
            return True

    def deduce_all_facts(self, facts):
        full_implications = self.rules.full_implications
        beta_triggers = self.rules.beta_triggers
        beta_rules = self.rules.beta_rules
        if isinstance(facts, dict):
            facts = facts.items()
        while facts:
            beta_maytrigger = set()
            for k, v in facts:
                if not self._tell(k, v) or v is None:
                    continue
                for key, value in full_implications[k, v]:
                    self._tell(key, value)
                beta_maytrigger.update(beta_triggers[k, v])
            facts = []
            for bidx in beta_maytrigger:
                bcond, bimpl = beta_rules[bidx]
                if all((self.get(k) is v for k, v in bcond)):
                    facts.append(bimpl)
#: sympy.core.kind
from sympy.multipledispatch.dispatcher import Dispatcher as Dispatcher
from sympy.core.kind import Kind
from sympy.multipledispatch.dispatcher import RaiseNotImplementedError as RaiseNotImplementedError
from sympy.core.kind import UndefinedKind
from sympy.multipledispatch.dispatcher import ambiguity_register_error_ignore_dup as ambiguity_register_error_ignore_dup
from sympy.multipledispatch.dispatcher import ambiguity_warn as ambiguity_warn
from sympy.core.kind import cacheit
from collections import defaultdict as defaultdict
from sympy.multipledispatch.dispatcher import str_signature as str_signature
class KindDispatcher:

    def __init__(self, name, commutative=False, doc=None):
        self.name = name
        self.doc = doc
        self.commutative = commutative
        self._dispatcher = Dispatcher(name)

    def __repr__(self):
        return '<dispatched %s>' % self.name

    def register(self, *types, **kwargs):
        on_ambiguity = kwargs.pop('on_ambiguity', None)
        if not on_ambiguity:
            if self.commutative:
                on_ambiguity = ambiguity_register_error_ignore_dup
            else:
                on_ambiguity = ambiguity_warn
        kwargs.update(on_ambiguity=on_ambiguity)
        if not len(types) == 2:
            raise RuntimeError('Only binary dispatch is supported, but got %s types: <%s>.' % (len(types), str_signature(types)))

        def _(func):
            self._dispatcher.add(types, func, **kwargs)
            if self.commutative:
                self._dispatcher.add(tuple(reversed(types)), func, **kwargs)
        return _

    def __call__(self, *args, **kwargs):
        if self.commutative:
            kinds = frozenset(args)
        else:
            kinds = []
            prev = None
            for a in args:
                if prev is not a:
                    kinds.append(a)
                    prev = a
        return self.dispatch_kinds(kinds, **kwargs)

    @cacheit
    def dispatch_kinds(self, kinds, **kwargs):
        if len(kinds) == 1:
            result, = kinds
            if not isinstance(result, Kind):
                raise RuntimeError('%s is not a kind.' % result)
            return result
        for i, kind in enumerate(kinds):
            if not isinstance(kind, Kind):
                raise RuntimeError('%s is not a kind.' % kind)
            if i == 0:
                result = kind
            else:
                prev_kind = result
                t1, t2 = (type(prev_kind), type(kind))
                k1, k2 = (prev_kind, kind)
                func = self._dispatcher.dispatch(t1, t2)
                if func is None and self.commutative:
                    func = self._dispatcher.dispatch(t2, t1)
                    k1, k2 = (k2, k1)
                if func is None:
                    result = UndefinedKind
                else:
                    result = func(k1, k2)
                if not isinstance(result, Kind):
                    raise RuntimeError('Dispatcher for {!r} and {!r} must return a Kind, but got {!r}'.format(prev_kind, kind, result))
        return result

    @property
    def __doc__(self):
        docs = ['Kind dispatcher : %s' % self.name, 'Note that support for this is experimental. See the docs for :class:`KindDispatcher` for details']
        if self.doc:
            docs.append(self.doc)
        s = 'Registered kind classes\n'
        s += '=' * len(s)
        docs.append(s)
        amb_sigs = []
        typ_sigs = defaultdict(list)
        for sigs in self._dispatcher.ordering[::-1]:
            key = self._dispatcher.funcs[sigs]
            typ_sigs[key].append(sigs)
        for func, sigs in typ_sigs.items():
            sigs_str = ', '.join(('<%s>' % str_signature(sig) for sig in sigs))
            if isinstance(func, RaiseNotImplementedError):
                amb_sigs.append(sigs_str)
                continue
            s = 'Inputs: %s\n' % sigs_str
            s += '-' * len(s) + '\n'
            if func.__doc__:
                s += func.__doc__.strip()
            else:
                s += func.__name__
            docs.append(s)
        if amb_sigs:
            s = 'Ambiguous kind classes\n'
            s += '=' * len(s)
            docs.append(s)
            s = '\n'.join(amb_sigs)
            docs.append(s)
        return '\n\n'.join(docs)
#: sympy.core.logic
from sympy.core.logic import Logic
def AndOr_Base__cls__flatten(cls, args):
    args_queue = list(args)
    res = []
    while True:
        try:
            arg = args_queue.pop(0)
        except IndexError:
            break
        if isinstance(arg, Logic):
            if isinstance(arg, cls):
                args_queue.extend(arg.args)
                continue
        res.append(arg)
    args = tuple(res)
    return args
#: sympy.core.mul
class NC_Marker:
    is_Order = False
    is_Mul = False
    is_Number = False
    is_Poly = False
    is_commutative = False
#: sympy.core.multidimensional
def apply_on_element(f, args, kwargs, n):
    if isinstance(n, int):
        structure = args[n]
        is_arg = True
    elif isinstance(n, str):
        structure = kwargs[n]
        is_arg = False

    def f_reduced(x):
        if hasattr(x, '__iter__'):
            return list(map(f_reduced, x))
        else:
            if is_arg:
                args[n] = x
            else:
                kwargs[n] = x
            return f(*args, **kwargs)
    return list(map(f_reduced, structure))
#: sympy.core.operations
def AssocOp__cls__flatten(cls, seq):
    new_seq = []
    while seq:
        o = seq.pop()
        if o.__class__ is cls:
            seq.extend(o.args)
        else:
            new_seq.append(o)
    new_seq.reverse()
    return ([], new_seq, None)
#: sympy.core.parameters
from contextlib import contextmanager as contextmanager
from sympy.core.parameters import global_parameters
@contextmanager
def distribute(x):
    old = global_parameters.distribute
    try:
        global_parameters.distribute = x
        yield
    finally:
        global_parameters.distribute = old
#: sympy.crypto.crypto#rest
from sympy.polys.domains.finitefield import FiniteField as FF
from sympy.matrices.dense import MutableDenseMatrix as Matrix
from sympy.crypto.crypto import NonInvertibleCipherWarning
from sympy.polys.polytools import Poly as Poly
from sympy.core.numbers import Rational as Rational
from sympy.core.symbol import Symbol as Symbol
from sympy.functions.combinatorial.numbers import reduced_totient as _carmichael
from sympy.functions.combinatorial.numbers import totient as _euler
from sympy.core.random import _randint as _randint
from sympy.core.random import _randrange as _randrange
from sympy.utilities.misc import as_int as as_int
from sympy.crypto.crypto import bifid10
from sympy.crypto.crypto import bifid5
from sympy.crypto.crypto import bifid6
from sympy.crypto.crypto import char_morse
from sympy.ntheory.modular import crt as crt
from itertools import cycle as cycle
from sympy.utilities.decorator import doctest_depends_on as doctest_depends_on
from sympy.ntheory.factor_ import factorint as factorint
from sympy.utilities.misc import filldedent as filldedent
from sympy.crypto.crypto import gcd
from sympy.external.ntheory import invert as invert
from sympy.ntheory.primetest import isprime as isprime
from sympy.crypto.crypto import morse_char
from sympy.utilities.iterables import multiset as multiset
from sympy.ntheory.generate import nextprime as nextprime
from sympy.ntheory.residue_ntheory import primitive_root as primitive_root
from sympy.crypto.crypto import reduce
from sympy.utilities.misc import translate as translate
from sympy.utilities.iterables import uniq as uniq
from sympy.crypto.crypto import uppercase
from sympy.crypto.crypto import whitespace
def AZ(s=None):
    if not s:
        return uppercase
    t = isinstance(s, str)
    if t:
        s = [s]
    rv = [check_and_join(i.upper().split(), uppercase, filter=True) for i in s]
    if t:
        return rv[0]
    return rv
def padded_key(key, symbols):
    syms = list(uniq(symbols))
    if len(syms) != len(symbols):
        extra = ''.join(sorted({i for i in symbols if symbols.count(i) > 1}))
        raise ValueError('duplicate characters in symbols: %s' % extra)
    extra = set(key) - set(syms)
    if extra:
        raise ValueError('characters in key but not symbols: %s' % ''.join(sorted(extra)))
    key0 = ''.join(list(uniq(key)))
    return key0 + translate(''.join(syms), None, key0)
def check_and_join(phrase, symbols=None, filter=None):
    rv = ''.join(''.join(phrase))
    if symbols is not None:
        symbols = check_and_join(symbols)
        missing = ''.join(sorted(set(rv) - set(symbols)))
        if missing:
            if not filter:
                raise ValueError('characters in phrase but not symbols: "%s"' % missing)
            rv = translate(rv, None, missing)
    return rv
def _prep(msg, key, alp, default=None):
    if not alp:
        if not default:
            alp = AZ()
            msg = AZ(msg)
            key = AZ(key)
        else:
            alp = default
    else:
        alp = ''.join(alp)
    key = check_and_join(key, alp, filter=True)
    msg = check_and_join(msg, alp, filter=True)
    return (msg, key, alp)
def cycle_list(k, n):
    k = k % n
    return list(range(k, n)) + list(range(k))
def encipher_shift(msg, key, symbols=None):
    msg, _, A = _prep(msg, '', symbols)
    shift = len(A) - key % len(A)
    key = A[shift:] + A[:shift]
    return translate(msg, key, A)
def decipher_shift(msg, key, symbols=None):
    return encipher_shift(msg, -key, symbols)
def encipher_rot13(msg, symbols=None):
    return encipher_shift(msg, 13, symbols)
def decipher_rot13(msg, symbols=None):
    return decipher_shift(msg, 13, symbols)
def encipher_affine(msg, key, symbols=None, _inverse=False):
    msg, _, A = _prep(msg, '', symbols)
    N = len(A)
    a, b = key
    assert gcd(a, N) == 1
    if _inverse:
        c = invert(a, N)
        d = -b * c
        a, b = (c, d)
    B = ''.join([A[(a * i + b) % N] for i in range(N)])
    return translate(msg, A, B)
def decipher_affine(msg, key, symbols=None):
    return encipher_affine(msg, key, symbols, _inverse=True)
def encipher_atbash(msg, symbols=None):
    return encipher_affine(msg, (25, 25), symbols)
def decipher_atbash(msg, symbols=None):
    return decipher_affine(msg, (25, 25), symbols)
def encipher_substitution(msg, old, new=None):
    return translate(msg, old, new)
def encipher_vigenere(msg, key, symbols=None):
    msg, key, A = _prep(msg, key, symbols)
    map = {c: i for i, c in enumerate(A)}
    key = [map[c] for c in key]
    N = len(map)
    k = len(key)
    rv = []
    for i, m in enumerate(msg):
        rv.append(A[(map[m] + key[i % k]) % N])
    rv = ''.join(rv)
    return rv
def decipher_vigenere(msg, key, symbols=None):
    msg, key, A = _prep(msg, key, symbols)
    map = {c: i for i, c in enumerate(A)}
    N = len(A)
    K = [map[c] for c in key]
    n = len(K)
    C = [map[c] for c in msg]
    rv = ''.join([A[(-K[i % n] + c) % N] for i, c in enumerate(C)])
    return rv
def encipher_hill(msg, key, symbols=None, pad='Q'):
    assert key.is_square
    assert len(pad) == 1
    msg, pad, A = _prep(msg, pad, symbols)
    map = {c: i for i, c in enumerate(A)}
    P = [map[c] for c in msg]
    N = len(A)
    k = key.cols
    n = len(P)
    m, r = divmod(n, k)
    if r:
        P = P + [map[pad]] * (k - r)
        m += 1
    rv = ''.join([A[c % N] for j in range(m) for c in list(key * Matrix(k, 1, [P[i] for i in range(k * j, k * (j + 1))]))])
    return rv
def decipher_hill(msg, key, symbols=None):
    assert key.is_square
    msg, _, A = _prep(msg, '', symbols)
    map = {c: i for i, c in enumerate(A)}
    C = [map[c] for c in msg]
    N = len(A)
    k = key.cols
    n = len(C)
    m, r = divmod(n, k)
    if r:
        C = C + [0] * (k - r)
        m += 1
    key_inv = key.inv_mod(N)
    rv = ''.join([A[p % N] for j in range(m) for p in list(key_inv * Matrix(k, 1, [C[i] for i in range(k * j, k * (j + 1))]))])
    return rv
def encipher_bifid(msg, key, symbols=None):
    msg, key, A = _prep(msg, key, symbols, bifid10)
    long_key = ''.join(uniq(key)) or A
    n = len(A) ** 0.5
    if n != int(n):
        raise ValueError('Length of alphabet (%s) is not a square number.' % len(A))
    N = int(n)
    if len(long_key) < N ** 2:
        long_key = list(long_key) + [x for x in A if x not in long_key]
    row_col = {ch: divmod(i, N) for i, ch in enumerate(long_key)}
    r, c = zip(*[row_col[x] for x in msg])
    rc = r + c
    ch = {i: ch for ch, i in row_col.items()}
    rv = ''.join((ch[i] for i in zip(rc[::2], rc[1::2])))
    return rv
def decipher_bifid(msg, key, symbols=None):
    msg, _, A = _prep(msg, '', symbols, bifid10)
    long_key = ''.join(uniq(key)) or A
    n = len(A) ** 0.5
    if n != int(n):
        raise ValueError('Length of alphabet (%s) is not a square number.' % len(A))
    N = int(n)
    if len(long_key) < N ** 2:
        long_key = list(long_key) + [x for x in A if x not in long_key]
    row_col = {ch: divmod(i, N) for i, ch in enumerate(long_key)}
    rc = [i for c in msg for i in row_col[c]]
    n = len(msg)
    rc = zip(*(rc[:n], rc[n:]))
    ch = {i: ch for ch, i in row_col.items()}
    rv = ''.join((ch[i] for i in rc))
    return rv
def bifid_square(key):
    A = ''.join(uniq(''.join(key)))
    n = len(A) ** 0.5
    if n != int(n):
        raise ValueError('Length of alphabet (%s) is not a square number.' % len(A))
    n = int(n)
    f = lambda i, j: Symbol(A[n * i + j])
    rv = Matrix(n, n, f)
    return rv
def encipher_bifid5(msg, key):
    msg, key, _ = _prep(msg.upper(), key.upper(), None, bifid5)
    key = padded_key(key, bifid5)
    return encipher_bifid(msg, '', key)
def decipher_bifid5(msg, key):
    msg, key, _ = _prep(msg.upper(), key.upper(), None, bifid5)
    key = padded_key(key, bifid5)
    return decipher_bifid(msg, '', key)
def bifid5_square(key=None):
    if not key:
        key = bifid5
    else:
        _, key, _ = _prep('', key.upper(), None, bifid5)
        key = padded_key(key, bifid5)
    return bifid_square(key)
def encipher_bifid6(msg, key):
    msg, key, _ = _prep(msg.upper(), key.upper(), None, bifid6)
    key = padded_key(key, bifid6)
    return encipher_bifid(msg, '', key)
def decipher_bifid6(msg, key):
    msg, key, _ = _prep(msg.upper(), key.upper(), None, bifid6)
    key = padded_key(key, bifid6)
    return decipher_bifid(msg, '', key)
def bifid6_square(key=None):
    if not key:
        key = bifid6
    else:
        _, key, _ = _prep('', key.upper(), None, bifid6)
        key = padded_key(key, bifid6)
    return bifid_square(key)
def _decipher_rsa_crt(i, d, factors):
    moduluses = [pow(i, d, p) for p in factors]
    result = crt(factors, moduluses)
    if not result:
        raise ValueError('CRT failed')
    return result[0]
def _rsa_key(*args, public=True, private=True, totient='Euler', index=None, multipower=None):
    if len(args) < 2:
        return False
    if totient not in ('Euler', 'Carmichael'):
        raise ValueError("The argument totient={} should either be 'Euler', 'Carmichalel'.".format(totient))
    if totient == 'Euler':
        _totient = _euler
    else:
        _totient = _carmichael
    if index is not None:
        index = as_int(index)
        if totient != 'Carmichael':
            raise ValueError("Setting the 'index' keyword argument requires totientnotation to be specified as 'Carmichael'.")
    primes, e = (args[:-1], args[-1])
    if not all((isprime(p) for p in primes)):
        new_primes = []
        for i in primes:
            new_primes.extend(factorint(i, multiple=True))
        primes = new_primes
    n = reduce(lambda i, j: i * j, primes)
    tally = multiset(primes)
    if all((v == 1 for v in tally.values())):
        phi = int(_totient(tally))
    else:
        if not multipower:
            NonInvertibleCipherWarning('Non-distinctive primes found in the factors {}. The cipher may not be decryptable for some numbers in the complete residue system Z[{}], but the cipher can still be valid if you restrict the domain to be the reduced residue system Z*[{}]. You can pass the flag multipower=True if you want to suppress this warning.'.format(primes, n, n)).warn(stacklevel=4)
        phi = int(_totient(tally))
    if gcd(e, phi) == 1:
        if public and (not private):
            if isinstance(index, int):
                e = e % phi
                e += index * phi
            return (n, e)
        if private and (not public):
            d = invert(e, phi)
            if isinstance(index, int):
                d += index * phi
            return (n, d)
    return False
def rsa_public_key(*args, **kwargs):
    return _rsa_key(*args, public=True, private=False, **kwargs)
def rsa_private_key(*args, **kwargs):
    return _rsa_key(*args, public=False, private=True, **kwargs)
def _encipher_decipher_rsa(i, key, factors=None):
    n, d = key
    if not factors:
        return pow(i, d, n)

    def _is_coprime_set(l):
        is_coprime_set = True
        for i in range(len(l)):
            for j in range(i + 1, len(l)):
                if gcd(l[i], l[j]) != 1:
                    is_coprime_set = False
                    break
        return is_coprime_set
    prod = reduce(lambda i, j: i * j, factors)
    if prod == n and _is_coprime_set(factors):
        return _decipher_rsa_crt(i, d, factors)
    return _encipher_decipher_rsa(i, key, factors=None)
def encipher_rsa(i, key, factors=None):
    return _encipher_decipher_rsa(i, key, factors=factors)
def decipher_rsa(i, key, factors=None):
    return _encipher_decipher_rsa(i, key, factors=factors)
def kid_rsa_public_key(a, b, A, B):
    M = a * b - 1
    e = A * M + a
    d = B * M + b
    n = (e * d - 1) // M
    return (n, e)
def kid_rsa_private_key(a, b, A, B):
    M = a * b - 1
    e = A * M + a
    d = B * M + b
    n = (e * d - 1) // M
    return (n, d)
def encipher_kid_rsa(msg, key):
    n, e = key
    return msg * e % n
def decipher_kid_rsa(msg, key):
    n, d = key
    return msg * d % n
def encode_morse(msg, sep='|', mapping=None):
    mapping = mapping or char_morse
    assert sep not in mapping
    word_sep = 2 * sep
    mapping[' '] = word_sep
    suffix = msg and msg[-1] in whitespace
    msg = (' ' if word_sep else '').join(msg.split())
    chars = set(''.join(msg.split()))
    ok = set(mapping.keys())
    msg = translate(msg, None, ''.join(chars - ok))
    morsestring = []
    words = msg.split()
    for word in words:
        morseword = []
        for letter in word:
            morseletter = mapping[letter]
            morseword.append(morseletter)
        word = sep.join(morseword)
        morsestring.append(word)
    return word_sep.join(morsestring) + (word_sep if suffix else '')
def decode_morse(msg, sep='|', mapping=None):
    mapping = mapping or morse_char
    word_sep = 2 * sep
    characterstring = []
    words = msg.strip(word_sep).split(word_sep)
    for word in words:
        letters = word.split(sep)
        chars = [mapping[c] for c in letters]
        word = ''.join(chars)
        characterstring.append(word)
    rv = ' '.join(characterstring)
    return rv
@doctest_depends_on(ground_types=['python', 'gmpy'])
def lfsr_sequence(key, fill, n):
    if not isinstance(key, list):
        raise TypeError('key must be a list')
    if not isinstance(fill, list):
        raise TypeError('fill must be a list')
    p = key[0].modulus()
    F = FF(p)
    s = fill
    k = len(fill)
    L = []
    for i in range(n):
        s0 = s[:]
        L.append(s[0])
        s = s[1:k]
        x = sum((int(key[i] * s0[i]) for i in range(k)))
        s.append(F(x))
    return L
def lfsr_autocorrelation(L, P, k):
    if not isinstance(L, list):
        raise TypeError('L (=%s) must be a list' % L)
    P = int(P)
    k = int(k)
    L0 = L[:P]
    L1 = L0 + L0[:k]
    L2 = [(-1) ** (int(L1[i]) + int(L1[i + k])) for i in range(P)]
    tot = sum(L2)
    return Rational(tot, P)
def lfsr_connection_polynomial(s):
    p = s[0].modulus()
    x = Symbol('x')
    C = 1 * x ** 0
    B = 1 * x ** 0
    m = 1
    b = 1 * x ** 0
    L = 0
    N = 0
    while N < len(s):
        if L > 0:
            dC = Poly(C).degree()
            r = min(L + 1, dC + 1)
            coeffsC = [C.subs(x, 0)] + [C.coeff(x ** i) for i in range(1, dC + 1)]
            d = (int(s[N]) + sum((coeffsC[i] * int(s[N - i]) for i in range(1, r)))) % p
        if L == 0:
            d = int(s[N]) * x ** 0
        if d == 0:
            m += 1
            N += 1
        if d > 0:
            if 2 * L > N:
                C = (C - d * (b ** (p - 2) % p) * x ** m * B).expand()
                m += 1
                N += 1
            else:
                T = C
                C = (C - d * (b ** (p - 2) % p) * x ** m * B).expand()
                L = N + 1 - L
                m = 1
                b = d
                B = T
                N += 1
    dC = Poly(C).degree()
    coeffsC = [C.subs(x, 0)] + [C.coeff(x ** i) for i in range(1, dC + 1)]
    return sum((coeffsC[i] % p * x ** i for i in range(dC + 1) if coeffsC[i] is not None))
def elgamal_private_key(digit=10, seed=None):
    randrange = _randrange(seed)
    p = nextprime(2 ** digit)
    return (p, primitive_root(p), randrange(2, p))
def elgamal_public_key(key):
    p, r, e = key
    return (p, r, pow(r, e, p))
def encipher_elgamal(i, key, seed=None):
    p, r, e = key
    if i < 0 or i >= p:
        raise ValueError('Message (%s) should be in range(%s)' % (i, p))
    randrange = _randrange(seed)
    a = randrange(2, p)
    return (pow(r, a, p), i * pow(e, a, p) % p)
def decipher_elgamal(msg, key):
    p, _, d = key
    c1, c2 = msg
    u = pow(c1, -d, p)
    return u * c2 % p
def dh_private_key(digit=10, seed=None):
    p = nextprime(2 ** digit)
    g = primitive_root(p)
    randrange = _randrange(seed)
    a = randrange(2, p)
    return (p, g, a)
def dh_public_key(key):
    p, g, a = key
    return (p, g, pow(g, a, p))
def dh_shared_key(key, b):
    p, _, x = key
    if 1 >= b or b >= p:
        raise ValueError(filldedent('\n            Value of b should be greater 1 and less\n            than prime %s.' % p))
    return pow(x, b, p)
def _legendre(a, p):
    sig = pow(a, (p - 1) // 2, p)
    if sig == 1:
        return 1
    elif sig == 0:
        return 0
    else:
        return -1
def _random_coprime_stream(n, seed=None):
    randrange = _randrange(seed)
    while True:
        y = randrange(n)
        if gcd(y, n) == 1:
            yield y
def gm_private_key(p, q, a=None):
    if p == q:
        raise ValueError('expected distinct primes, got two copies of %i' % p)
    elif not isprime(p) or not isprime(q):
        raise ValueError('first two arguments must be prime, got %i of %i' % (p, q))
    elif p == 2 or q == 2:
        raise ValueError('first two arguments must not be even, got %i of %i' % (p, q))
    return (p, q)
def gm_public_key(p, q, a=None, seed=None):
    p, q = gm_private_key(p, q)
    N = p * q
    if a is None:
        randrange = _randrange(seed)
        while True:
            a = randrange(N)
            if _legendre(a, p) == _legendre(a, q) == -1:
                break
    elif _legendre(a, p) != -1 or _legendre(a, q) != -1:
        return False
    return (a, N)
def encipher_gm(i, key, seed=None):
    if i < 0:
        raise ValueError('message must be a non-negative integer: got %d instead' % i)
    a, N = key
    bits = []
    while i > 0:
        bits.append(i % 2)
        i //= 2
    gen = _random_coprime_stream(N, seed)
    rev = reversed(bits)
    encode = lambda b: next(gen) ** 2 * pow(a, b) % N
    return [encode(b) for b in rev]
def decipher_gm(message, key):
    p, q = key
    res = lambda m, p: _legendre(m, p) > 0
    bits = [res(m, p) * res(m, q) for m in message]
    m = 0
    for b in bits:
        m <<= 1
        m += not b
    return m
def encipher_railfence(message, rails):
    r = list(range(rails))
    p = cycle(r + r[-2:0:-1])
    return ''.join(sorted(message, key=lambda i: next(p)))
def decipher_railfence(ciphertext, rails):
    r = list(range(rails))
    p = cycle(r + r[-2:0:-1])
    idx = sorted(range(len(ciphertext)), key=lambda i: next(p))
    res = [''] * len(ciphertext)
    for i, c in zip(idx, ciphertext):
        res[i] = c
    return ''.join(res)
def bg_private_key(p, q):
    if not isprime(p) or not isprime(q):
        raise ValueError('the two arguments must be prime, got %i and %i' % (p, q))
    elif p == q:
        raise ValueError('the two arguments must be distinct, got two copies of %i. ' % p)
    elif (p - 3) % 4 != 0 or (q - 3) % 4 != 0:
        raise ValueError('the two arguments must be congruent to 3 mod 4, got %i and %i' % (p, q))
    return (p, q)
def bg_public_key(p, q):
    p, q = bg_private_key(p, q)
    N = p * q
    return N
def encipher_bg(i, key, seed=None):
    if i < 0:
        raise ValueError('message must be a non-negative integer: got %d instead' % i)
    enc_msg = []
    while i > 0:
        enc_msg.append(i % 2)
        i //= 2
    enc_msg.reverse()
    L = len(enc_msg)
    r = _randint(seed)(2, key - 1)
    x = r ** 2 % key
    x_L = pow(int(x), int(2 ** L), int(key))
    rand_bits = []
    for _ in range(L):
        rand_bits.append(x % 2)
        x = x ** 2 % key
    encrypt_msg = [m ^ b for m, b in zip(enc_msg, rand_bits)]
    return (encrypt_msg, x_L)
def decipher_bg(message, key):
    p, q = key
    encrypt_msg, y = message
    public_key = p * q
    L = len(encrypt_msg)
    p_t = ((p + 1) / 4) ** L
    q_t = ((q + 1) / 4) ** L
    r_p = pow(int(y), int(p_t), int(p))
    r_q = pow(int(y), int(q_t), int(q))
    x = (q * invert(q, p) * r_p + p * invert(p, q) * r_q) % public_key
    orig_bits = []
    for _ in range(L):
        orig_bits.append(x % 2)
        x = x ** 2 % public_key
    orig_msg = 0
    for m, b in zip(encrypt_msg, orig_bits):
        orig_msg = orig_msg * 2
        orig_msg += m ^ b
    return orig_msg
#: sympy.diffgeom.diffgeom
from sympy.matrices.immutable import ImmutableDenseMatrix as Matrix
from sympy.core.sympify import _sympify as _sympify
from sympy.solvers.solvers import solve as solve
from sympy.utilities.exceptions import sympy_deprecation_warning as sympy_deprecation_warning
def dummyfy(args, exprs):
    d_args = Matrix([s.as_dummy() for s in args])
    reps = dict(zip(args, d_args))
    d_exprs = Matrix([_sympify(expr).subs(reps) for expr in exprs])
    return (d_args, d_exprs)
def CoordSystem__static___fill_gaps_in_transformations():
    raise NotImplementedError
def CoordSystem__static___inv_transf(from_coords, to_exprs):
    inv_from = [i.as_dummy() for i in from_coords]
    inv_to = solve([t[0] - t[1] for t in zip(inv_from, to_exprs)], list(from_coords), dict=True)[0]
    inv_to = [inv_to[fc] for fc in from_coords]
    return (Matrix(inv_from), Matrix(inv_to))
def CoordSystem__connect_to(self, to_sys, from_coords, to_exprs, inverse=True, fill_in_gaps=False):
    sympy_deprecation_warning("\n            The CoordSystem.connect_to() method is deprecated. Instead,\n            generate a new instance of CoordSystem with the 'relations'\n            keyword argument (CoordSystem classes are now immutable).\n            ", deprecated_since_version='1.7', active_deprecations_target='deprecated-diffgeom-mutable')
    from_coords, to_exprs = dummyfy(from_coords, to_exprs)
    self.transforms[to_sys] = (Matrix(from_coords), Matrix(to_exprs))
    if inverse:
        to_sys.transforms[self] = self._inv_transf(from_coords, to_exprs)
    if fill_in_gaps:
        self._fill_gaps_in_transformations()
#: sympy.external.importtools
import re as re
_component_re = re.compile('(\\d+ | [a-z]+ | \\.)', re.VERBOSE)
def version_tuple(vstring):
    components = []
    for x in _component_re.split(vstring):
        if x and x != '.':
            try:
                x = int(x)
            except ValueError:
                pass
            components.append(x)
    return tuple(components)
#: sympy.functions.elementary.trigonometric
def ReciprocalTrigonometricFunction___calculate_reciprocal(self, method_name, *args, **kwargs):
    t = self._call_reciprocal(method_name, *args, **kwargs)
    return 1 / t if t is not None else t
def ReciprocalTrigonometricFunction___call_reciprocal(self, method_name, *args, **kwargs):
    o = self._reciprocal_of(self.args[0])
    return getattr(o, method_name)(*args, **kwargs)
def ReciprocalTrigonometricFunction__fdiff(self, argindex=1):
    return -self._calculate_reciprocal('fdiff', argindex) / self ** 2
#: sympy.geometry.entity
def GeometryEntity__ambient_dimension(self):
    raise NotImplementedError()
def GeometryEntity__bounds(self):
    raise NotImplementedError()
def GeometryEntity__intersection(self, o):
    raise NotImplementedError()
def GeometryEntity__is_similar(self, other):
    raise NotImplementedError()
#: sympy.geometry.line
def LinearEntity__contains(self, other):
    raise NotImplementedError()
#: sympy.holonomic.holonomic
from sympy.polys.polyclasses import DMF as DMF
from sympy.polys.fields import FracElement as FracElement
from sympy.polys.rings import PolyElement as PolyElement
from sympy.holonomic.holonomic import S
from sympy.core.sympify import sympify as sympify
def DMFdiff(frac, K):
    if not isinstance(frac, DMF):
        return frac.diff()
    p = K.numer(frac)
    q = K.denom(frac)
    sol_num = -p * q.diff() + q * p.diff()
    sol_denom = q ** 2
    return K((sol_num.to_list(), sol_denom.to_list()))
def DMFsubs(frac, x0, mpm=False):
    if not isinstance(frac, DMF):
        return frac
    p = frac.num
    q = frac.den
    sol_p = S.Zero
    sol_q = S.Zero
    if mpm:
        from mpmath import mp
    for i, j in enumerate(reversed(p)):
        if mpm:
            j = sympify(j)._to_mpmath(mp.prec)
        sol_p += j * x0 ** i
    for i, j in enumerate(reversed(q)):
        if mpm:
            j = sympify(j)._to_mpmath(mp.prec)
        sol_q += j * x0 ** i
    if isinstance(sol_p, (PolyElement, FracElement)):
        sol_p = sol_p.as_expr()
    if isinstance(sol_q, (PolyElement, FracElement)):
        sol_q = sol_q.as_expr()
    return sol_p / sol_q
#: sympy.holonomic.holonomicerrors
def BaseHolonomicError__new(self, *args):
    raise NotImplementedError('abstract base class')
#: sympy.integrals.heurisch
from sympy.core.symbol import Dummy as Dummy
from sympy.integrals.heurisch import _bessel_table
from sympy.functions.special.bessel import besseli as besseli
from sympy.functions.special.bessel import besselj as besselj
from sympy.functions.special.bessel import besselk as besselk
from sympy.functions.special.bessel import bessely as bessely
from sympy.polys.polytools import cancel as cancel
from sympy.functions.special.bessel import hankel1 as hankel1
from sympy.functions.special.bessel import hankel2 as hankel2
from sympy.functions.special.bessel import jn as jn
from sympy.functions.special.bessel import yn as yn
class BesselTable:

    def __init__(self):
        self.table = {}
        self.n = Dummy('n')
        self.z = Dummy('z')
        self._create_table()

    def _create_table(t):
        table, n, z = (t.table, t.n, t.z)
        for f in (besselj, bessely, hankel1, hankel2):
            table[f] = (f(n - 1, z) - n * f(n, z) / z, (n - 1) * f(n - 1, z) / z - f(n, z))
        f = besseli
        table[f] = (f(n - 1, z) - n * f(n, z) / z, (n - 1) * f(n - 1, z) / z + f(n, z))
        f = besselk
        table[f] = (-f(n - 1, z) - n * f(n, z) / z, (n - 1) * f(n - 1, z) / z - f(n, z))
        for f in (jn, yn):
            table[f] = (f(n - 1, z) - (n + 1) * f(n, z) / z, (n - 1) * f(n - 1, z) / z - f(n, z))

    def diffs(t, f, n, z):
        if f in t.table:
            diff0, diff1 = t.table[f]
            repl = [(t.n, n), (t.z, z)]
            return (diff0.subs(repl), diff1.subs(repl))

    def has(t, f):
        return f in t.table
class DiffCache:

    def __init__(self, x):
        self.cache = {}
        self.x = x
        global _bessel_table
        if not _bessel_table:
            _bessel_table = BesselTable()

    def get_diff(self, f):
        cache = self.cache
        if f in cache:
            pass
        elif not hasattr(f, 'func') or not _bessel_table.has(f.func):
            cache[f] = cancel(f.diff(self.x))
        else:
            n, z = f.args
            d0, d1 = _bessel_table.diffs(f.func, n, z)
            dz = self.get_diff(z)
            cache[f] = d0 * dz
            cache[f.func(n - 1, z)] = d1 * dz
        return cache[f]
#: sympy.integrals.intpoly
def plot_polytope(poly):
    from sympy.plotting.plot import Plot, List2DSeries
    xl = [vertex.x for vertex in poly.vertices]
    yl = [vertex.y for vertex in poly.vertices]
    xl.append(poly.vertices[0].x)
    yl.append(poly.vertices[0].y)
    l2ds = List2DSeries(xl, yl)
    p = Plot(l2ds, axes='label_axes=True')
    p.show()
def plot_polynomial(expr):
    from sympy.plotting.plot import plot3d, plot
    gens = expr.free_symbols
    if len(gens) == 2:
        plot3d(expr)
    else:
        plot(expr)
#: sympy.integrals.laplace
from sympy.functions.elementary.complexes import Abs as Abs
from sympy.core.add import Add as Add
from sympy.logic.boolalg import And as And
from sympy.core.function import AppliedUndef as AppliedUndef
from sympy.core.function import Derivative as Derivative
from sympy.functions.special.delta_functions import DiracDelta as DiracDelta
from sympy.core.symbol import Dummy as Dummy
from sympy.core.relational import Equality as Eq
from sympy.core.expr import Expr as Expr
from sympy.core.relational import GreaterThan as Ge
from sympy.core.relational import StrictGreaterThan as Gt
from sympy.functions.special.delta_functions import Heaviside as Heaviside
from sympy.integrals.laplace import I
from sympy.integrals.integrals import Integral as Integral
from sympy.integrals.transforms import IntegralTransformError as IntegralTransformError
from sympy.integrals.laplace import InverseLaplaceTransform
from sympy.integrals.laplace import LaplaceTransform
from sympy.functions.elementary.miscellaneous import Max as Max
from sympy.functions.elementary.miscellaneous import Min as Min
from sympy.core.mul import Mul as Mul
from sympy.core.relational import Unequality as Ne
from sympy.logic.boolalg import Or as Or
from sympy.functions.elementary.piecewise import Piecewise as Piecewise
from sympy.polys.polytools import Poly as Poly
from sympy.core.relational import Relational as Relational
from sympy.integrals.laplace import S
from sympy.functions.special.singularity_functions import SingularityFunction as SingularityFunction
from sympy.core.symbol import Wild as Wild
from sympy.core.function import WildFunction as WildFunction
from sympy.integrals.laplace import _LT_level
from sympy.core.relational import _canonical as _canonical
from sympy.integrals.laplace import _debug
from sympy.integrals.laplace import _inverse_laplace_apply_prog_rules
from sympy.integrals.laplace import _inverse_laplace_apply_simple_rules
from sympy.integrals.laplace import _inverse_laplace_build_rules
from sympy.integrals.laplace import _inverse_laplace_diff
from sympy.integrals.laplace import _inverse_laplace_early_prog_rules
from sympy.integrals.laplace import _inverse_laplace_expand
from sympy.integrals.laplace import _inverse_laplace_freq_shift
from sympy.integrals.laplace import _inverse_laplace_irrational
from sympy.integrals.laplace import _inverse_laplace_rational
from sympy.integrals.laplace import _inverse_laplace_time_diff
from sympy.integrals.laplace import _inverse_laplace_time_shift
from sympy.integrals.laplace import _inverse_laplace_transform
from sympy.integrals.laplace import _inverse_laplace_transform_integration
from sympy.integrals.laplace import _laplace_apply_prog_rules
from sympy.integrals.laplace import _laplace_apply_simple_rules
from sympy.integrals.laplace import _laplace_build_rules
from sympy.integrals.laplace import _laplace_deep_collect
from sympy.integrals.laplace import _laplace_expand
from sympy.integrals.laplace import _laplace_rule_delta
from sympy.integrals.laplace import _laplace_rule_diff
from sympy.integrals.laplace import _laplace_rule_exp
from sympy.integrals.laplace import _laplace_rule_heaviside
from sympy.integrals.laplace import _laplace_rule_sdiff
from sympy.integrals.laplace import _laplace_rule_timescale
from sympy.integrals.laplace import _laplace_rule_trig
from sympy.integrals.laplace import _laplace_transform
from sympy.integrals.laplace import _laplace_transform_integration
from sympy.integrals.laplace import _laplace_trig_expsum
from sympy.integrals.laplace import _laplace_trig_ltex
from sympy.integrals.laplace import _laplace_trig_split
from sympy.polys.matrices.linsolve import _lin_eq2dict as _lin_eq2dict
from sympy.integrals.laplace import _piecewise_to_heaviside
from sympy.integrals.transforms import _simplify as _simplify
from sympy.integrals.laplace import _simplifyconds
from sympy.functions.elementary.complexes import arg as arg
from sympy.functions.special.bessel import besselj as besselj
from sympy.logic.boolalg import conjuncts as conjuncts
from sympy.functions.elementary.trigonometric import cos as cos
from sympy.functions.elementary.hyperbolic import cosh as cosh
from sympy.core.function import diff as diff
from sympy.logic.boolalg import disjuncts as disjuncts
from sympy.functions.special.error_functions import erf as erf
from sympy.functions.special.error_functions import erfc as erfc
from sympy.functions.elementary.exponential import exp as exp
from sympy.core.function import expand as expand
from sympy.core.function import expand_complex as expand_complex
from sympy.core.function import expand_mul as expand_mul
from sympy.core.function import expand_trig as expand_trig
from sympy.functions.elementary.complexes import im as im
from sympy.integrals.integrals import integrate as integrate
from sympy.functions.elementary.exponential import log as log
from sympy.core.sorting import ordered as ordered
from sympy.functions.elementary.complexes import periodic_argument as periodic_argument
from sympy.integrals.laplace import pi
from sympy.functions.elementary.piecewise import piecewise_exclusive as piecewise_exclusive
from sympy.functions.elementary.complexes import polar_lift as polar_lift
from sympy.core.mul import prod as prod
from sympy.functions.elementary.complexes import re as re
from sympy.polys.polyroots import roots as roots
from sympy.functions.elementary.trigonometric import sin as sin
from sympy.functions.elementary.trigonometric import sinc as sinc
from sympy.functions.elementary.hyperbolic import sinh as sinh
from sympy.functions.elementary.miscellaneous import sqrt as sqrt
from sympy.core.symbol import symbols as symbols
import sympy as sympy
import sys as sys
from sympy.logic.boolalg import to_cnf as to_cnf
def DEBUG_WRAP(func):

    def wrap(*args, **kwargs):
        from sympy import SYMPY_DEBUG
        global _LT_level
        if not SYMPY_DEBUG:
            return func(*args, **kwargs)
        if _LT_level == 0:
            print('\n' + '-' * 78, file=sys.stderr)
        print('-LT- %s%s%s' % ('  ' * _LT_level, func.__name__, args), file=sys.stderr)
        _LT_level += 1
        if func.__name__ == '_laplace_transform_integration' or func.__name__ == '_inverse_laplace_transform_integration':
            sympy.SYMPY_DEBUG = False
            print('**** %sIntegrating ...' % ('  ' * _LT_level), file=sys.stderr)
            result = func(*args, **kwargs)
            sympy.SYMPY_DEBUG = True
        else:
            result = func(*args, **kwargs)
        _LT_level -= 1
        print('-LT- %s---> %s' % ('  ' * _LT_level, result), file=sys.stderr)
        if _LT_level == 0:
            print('-' * 78 + '\n', file=sys.stderr)
        return result
    return wrap
@DEBUG_WRAP
def expand_dirac_delta(expr):
    return _lin_eq2dict(expr, expr.atoms(DiracDelta))
@DEBUG_WRAP
def _laplace_transform_integration(f, t, s_, *, simplify):
    s = Dummy('s')
    if f.has(DiracDelta):
        return None
    F = integrate(f * exp(-s * t), (t, S.Zero, S.Infinity))
    if not F.has(Integral):
        return (_simplify(F.subs(s, s_), simplify), S.NegativeInfinity, S.true)
    if not F.is_Piecewise:
        return None
    F, cond = F.args[0]
    if F.has(Integral):
        return None

    def process_conds(conds):
        from sympy.solvers.inequalities import _solve_inequality
        a = S.NegativeInfinity
        aux = S.true
        conds = conjuncts(to_cnf(conds))
        p, q, w1, w2, w3, w4, w5 = symbols('p q w1 w2 w3 w4 w5', cls=Wild, exclude=[s])
        patterns = (p * Abs(arg((s + w3) * q)) < w2, p * Abs(arg((s + w3) * q)) <= w2, Abs(periodic_argument((s + w3) ** p * q, w1)) < w2, Abs(periodic_argument((s + w3) ** p * q, w1)) <= w2, Abs(periodic_argument(polar_lift(s + w3) ** p * q, w1)) < w2, Abs(periodic_argument(polar_lift(s + w3) ** p * q, w1)) <= w2)
        for c in conds:
            a_ = S.Infinity
            aux_ = []
            for d in disjuncts(c):
                if d.is_Relational and s in d.rhs.free_symbols:
                    d = d.reversed
                if d.is_Relational and isinstance(d, (Ge, Gt)):
                    d = d.reversedsign
                for pat in patterns:
                    m = d.match(pat)
                    if m:
                        break
                if m and m[q].is_positive and (m[w2] / m[p] == pi / 2):
                    d = -re(s + m[w3]) < 0
                m = d.match(p - cos(w1 * Abs(arg(s * w5)) * w2) * Abs(s ** w3) ** w4 < 0)
                if not m:
                    m = d.match(cos(p - Abs(periodic_argument(s ** w1 * w5, q)) * w2) * Abs(s ** w3) ** w4 < 0)
                if not m:
                    m = d.match(p - cos(Abs(periodic_argument(polar_lift(s) ** w1 * w5, q)) * w2) * Abs(s ** w3) ** w4 < 0)
                if m and all((m[wild].is_positive for wild in [w1, w2, w3, w4, w5])):
                    d = re(s) > m[p]
                d_ = d.replace(re, lambda x: x.expand().as_real_imag()[0]).subs(re(s), t)
                if not d.is_Relational or d.rel_op in ('==', '!=') or d_.has(s) or (not d_.has(t)):
                    aux_ += [d]
                    continue
                soln = _solve_inequality(d_, t)
                if not soln.is_Relational or soln.rel_op in ('==', '!='):
                    aux_ += [d]
                    continue
                if soln.lts == t:
                    return None
                else:
                    a_ = Min(soln.lts, a_)
            if a_ is not S.Infinity:
                a = Max(a_, a)
            else:
                aux = And(aux, Or(*aux_))
        return (a, aux.canonical if aux.is_Relational else aux)
    conds = [process_conds(c) for c in disjuncts(cond)]
    conds2 = [x for x in conds if x[1] != S.false and x[0] is not S.NegativeInfinity]
    if not conds2:
        conds2 = [x for x in conds if x[1] != S.false]
    conds = list(ordered(conds2))

    def cnt(expr):
        if expr in (True, False):
            return 0
        return expr.count_ops()
    conds.sort(key=lambda x: (-x[0], cnt(x[1])))
    if not conds:
        return None
    a, aux = conds[0]

    def sbs(expr):
        return expr.subs(s, s_)
    if simplify:
        F = _simplifyconds(F, s, a)
        aux = _simplifyconds(aux, s, a)
    return (_simplify(F.subs(s, s_), simplify), sbs(a), _canonical(sbs(aux)))
@DEBUG_WRAP
def _laplace_deep_collect(f, t):
    if not isinstance(f, Expr):
        return f
    if (p := f.as_poly(t)) is not None:
        return p.as_expr()
    func = f.func
    args = [_laplace_deep_collect(arg, t) for arg in f.args]
    return func(*args)
@DEBUG_WRAP
def _laplace_rule_timescale(f, t, s):
    a = Wild('a', exclude=[t])
    g = WildFunction('g', nargs=1)
    ma1 = f.match(g)
    if ma1:
        arg = ma1[g].args[0].collect(t)
        ma2 = arg.match(a * t)
        if ma2 and ma2[a].is_positive and (ma2[a] != 1):
            _debug('     rule: time scaling (4.1.4)')
            r, pr, cr = _laplace_transform(1 / ma2[a] * ma1[g].func(t), t, s / ma2[a], simplify=False)
            return (r, pr, cr)
    return None
@DEBUG_WRAP
def _laplace_rule_heaviside(f, t, s):
    a = Wild('a', exclude=[t])
    y = Wild('y')
    g = Wild('g')
    if (ma1 := f.match(Heaviside(y) * g)):
        if (ma2 := ma1[y].match(t - a)):
            if ma2[a].is_positive:
                _debug('     rule: time shift (4.1.4)')
                r, pr, cr = _laplace_transform(ma1[g].subs(t, t + ma2[a]), t, s, simplify=False)
                return (exp(-ma2[a] * s) * r, pr, cr)
            if ma2[a].is_negative:
                _debug('     rule: Heaviside factor; negative time shift (4.1.4)')
                r, pr, cr = _laplace_transform(ma1[g], t, s, simplify=False)
                return (r, pr, cr)
        if (ma2 := ma1[y].match(a - t)):
            if ma2[a].is_positive:
                _debug('     rule: Heaviside window open')
                r, pr, cr = _laplace_transform((1 - Heaviside(t - ma2[a])) * ma1[g], t, s, simplify=False)
                return (r, pr, cr)
            if ma2[a].is_negative:
                _debug('     rule: Heaviside window closed')
                return (0, 0, S.true)
    return None
@DEBUG_WRAP
def _laplace_rule_exp(f, t, s):
    a = Wild('a', exclude=[t])
    y = Wild('y')
    z = Wild('z')
    ma1 = f.match(exp(y) * z)
    if ma1:
        ma2 = ma1[y].collect(t).match(a * t)
        if ma2:
            _debug('     rule: multiply with exp (4.1.5)')
            r, pr, cr = _laplace_transform(ma1[z], t, s - ma2[a], simplify=False)
            return (r, pr + re(ma2[a]), cr)
    return None
@DEBUG_WRAP
def _laplace_rule_delta(f, t, s):
    a = Wild('a', exclude=[t])
    b = Wild('b', exclude=[t])
    y = Wild('y')
    z = Wild('z')
    ma1 = f.match(DiracDelta(y) * z)
    if ma1 and (not ma1[z].has(DiracDelta)):
        ma2 = ma1[y].collect(t).match(b * t - a)
        if ma2:
            _debug('     rule: multiply with DiracDelta')
            loc = ma2[a] / ma2[b]
            if re(loc) >= 0 and im(loc) == 0:
                fn = exp(-ma2[a] / ma2[b] * s) * ma1[z]
                if fn.has(sin, cos):
                    fn = fn.rewrite(sinc).ratsimp()
                n, d = [x.subs(t, ma2[a] / ma2[b]) for x in fn.as_numer_denom()]
                if d != 0:
                    return (n / d / ma2[b], S.NegativeInfinity, S.true)
                else:
                    return None
            else:
                return (0, S.NegativeInfinity, S.true)
        if ma1[y].is_polynomial(t):
            ro = roots(ma1[y], t)
            if ro != {} and set(ro.values()) == {1}:
                slope = diff(ma1[y], t)
                r = Add(*[exp(-x * s) * ma1[z].subs(t, s) / slope.subs(t, x) for x in list(ro.keys()) if im(x) == 0 and re(x) >= 0])
                return (r, S.NegativeInfinity, S.true)
    return None
@DEBUG_WRAP
def _laplace_trig_split(fn):
    trigs = [S.One]
    other = [S.One]
    for term in Mul.make_args(fn):
        if term.has(sin, cos, sinh, cosh, exp):
            trigs.append(term)
        else:
            other.append(term)
    f = Mul(*trigs)
    g = Mul(*other)
    return (f, g)
@DEBUG_WRAP
def _laplace_trig_expsum(f, t):
    c1 = Wild('c1', exclude=[t])
    c0 = Wild('c0', exclude=[t])
    p = Wild('p', exclude=[t])
    xm = []
    xn = []
    x1 = f.rewrite(exp).expand()
    for term in Add.make_args(x1):
        if not term.has(t):
            xm.append({'k': term, 'a': 0, re: 0, im: 0})
            continue
        term = _laplace_deep_collect(term.powsimp(combine='exp'), t)
        if (r := term.match(p * exp(c1 * t + c0))) is not None:
            xm.append({'k': r[p] * exp(r[c0]), 'a': r[c1], re: re(r[c1]), im: im(r[c1])})
        else:
            xn.append(term)
    return (xm, xn)
@DEBUG_WRAP
def _laplace_trig_ltex(xm, t, s):
    results = []
    planes = []

    def _simpc(coeffs):
        nc = coeffs.copy()
        for k in range(len(nc)):
            ri = nc[k].as_real_imag()
            if ri[0].has(im):
                nc[k] = nc[k].rewrite(cos)
            else:
                nc[k] = (ri[0] + I * ri[1]).rewrite(cos)
        return nc

    def _quadpole(t1, k1, k2, k3, s):
        a, k0, a_r, a_i = (t1['a'], t1['k'], t1[re], t1[im])
        nc = [k0 + k1 + k2 + k3, a * (k0 + k1 - k2 - k3) - 2 * I * a_i * k1 + 2 * I * a_i * k2, a ** 2 * (-k0 - k1 - k2 - k3) + a * (4 * I * a_i * k0 + 4 * I * a_i * k3) + 4 * a_i ** 2 * k0 + 4 * a_i ** 2 * k3, a ** 3 * (-k0 - k1 + k2 + k3) + a ** 2 * (4 * I * a_i * k0 + 2 * I * a_i * k1 - 2 * I * a_i * k2 - 4 * I * a_i * k3) + a * (4 * a_i ** 2 * k0 - 4 * a_i ** 2 * k3)]
        dc = [S.One, S.Zero, 2 * a_i ** 2 - 2 * a_r ** 2, S.Zero, a_i ** 4 + 2 * a_i ** 2 * a_r ** 2 + a_r ** 4]
        n = Add(*[x * s ** y for x, y in zip(_simpc(nc), range(len(nc))[::-1])])
        d = Add(*[x * s ** y for x, y in zip(dc, range(len(dc))[::-1])])
        return n / d

    def _ccpole(t1, k1, s):
        a, k0, a_r, a_i = (t1['a'], t1['k'], t1[re], t1[im])
        nc = [k0 + k1, -a * k0 - a * k1 + 2 * I * a_i * k0]
        dc = [S.One, -2 * a_r, a_i ** 2 + a_r ** 2]
        n = Add(*[x * s ** y for x, y in zip(_simpc(nc), range(len(nc))[::-1])])
        d = Add(*[x * s ** y for x, y in zip(dc, range(len(dc))[::-1])])
        return n / d

    def _rspole(t1, k2, s):
        a, k0, a_r, a_i = (t1['a'], t1['k'], t1[re], t1[im])
        nc = [k0 + k2, a * k0 - a * k2 - 2 * I * a_i * k0]
        dc = [S.One, -2 * I * a_i, -a_i ** 2 - a_r ** 2]
        n = Add(*[x * s ** y for x, y in zip(_simpc(nc), range(len(nc))[::-1])])
        d = Add(*[x * s ** y for x, y in zip(dc, range(len(dc))[::-1])])
        return n / d

    def _sypole(t1, k3, s):
        a, k0 = (t1['a'], t1['k'])
        nc = [k0 + k3, a * (k0 - k3)]
        dc = [S.One, S.Zero, -a ** 2]
        n = Add(*[x * s ** y for x, y in zip(_simpc(nc), range(len(nc))[::-1])])
        d = Add(*[x * s ** y for x, y in zip(dc, range(len(dc))[::-1])])
        return n / d

    def _simplepole(t1, s):
        a, k0 = (t1['a'], t1['k'])
        n = k0
        d = s - a
        return n / d
    while len(xm) > 0:
        t1 = xm.pop()
        i_imagsym = None
        i_realsym = None
        i_pointsym = None
        for i in range(len(xm)):
            real_eq = t1[re] == xm[i][re]
            realsym = t1[re] == -xm[i][re]
            imag_eq = t1[im] == xm[i][im]
            imagsym = t1[im] == -xm[i][im]
            if realsym and imagsym and (t1[re] != 0) and (t1[im] != 0):
                i_pointsym = i
            elif realsym and imag_eq and (t1[re] != 0):
                i_realsym = i
            elif real_eq and imagsym and (t1[im] != 0):
                i_imagsym = i
        if i_imagsym is not None and i_realsym is not None and (i_pointsym is not None):
            results.append(_quadpole(t1, xm[i_imagsym]['k'], xm[i_realsym]['k'], xm[i_pointsym]['k'], s))
            planes.append(Abs(re(t1['a'])))
            indices_to_pop = [i_imagsym, i_realsym, i_pointsym]
            indices_to_pop.sort(reverse=True)
            for i in indices_to_pop:
                xm.pop(i)
        elif i_imagsym is not None:
            results.append(_ccpole(t1, xm[i_imagsym]['k'], s))
            planes.append(t1[re])
            xm.pop(i_imagsym)
        elif i_realsym is not None:
            results.append(_rspole(t1, xm[i_realsym]['k'], s))
            planes.append(Abs(t1[re]))
            xm.pop(i_realsym)
        elif i_pointsym is not None:
            results.append(_sypole(t1, xm[i_pointsym]['k'], s))
            planes.append(Abs(t1[re]))
            xm.pop(i_pointsym)
        else:
            results.append(_simplepole(t1, s))
            planes.append(t1[re])
    return (Add(*results), Max(*planes))
@DEBUG_WRAP
def _laplace_rule_trig(fn, t_, s):
    t = Dummy('t', real=True)
    if not fn.has(sin, cos, sinh, cosh):
        return None
    f, g = _laplace_trig_split(fn.subs(t_, t))
    xm, xn = _laplace_trig_expsum(f, t)
    if len(xn) > 0:
        return None
    if not g.has(t):
        r, p = _laplace_trig_ltex(xm, t, s)
        return (g * r, p, S.true)
    else:
        planes = []
        results = []
        G, G_plane, G_cond = _laplace_transform(g, t, s, simplify=False)
        for x1 in xm:
            results.append(x1['k'] * G.subs(s, s - x1['a']))
            planes.append(G_plane + re(x1['a']))
    return (Add(*results).subs(t, t_), Max(*planes), G_cond)
@DEBUG_WRAP
def _laplace_rule_diff(f, t, s):
    a = Wild('a', exclude=[t])
    n = Wild('n', exclude=[t])
    g = WildFunction('g')
    ma1 = f.match(a * Derivative(g, (t, n)))
    if ma1 and ma1[n].is_integer:
        m = [z.has(t) for z in ma1[g].args]
        if sum(m) == 1:
            _debug('     rule: time derivative (4.1.8)')
            d = []
            for k in range(ma1[n]):
                if k == 0:
                    y = ma1[g].subs(t, 0)
                else:
                    y = Derivative(ma1[g], (t, k)).subs(t, 0)
                d.append(s ** (ma1[n] - k - 1) * y)
            r, pr, cr = _laplace_transform(ma1[g], t, s, simplify=False)
            return (ma1[a] * (s ** ma1[n] * r - Add(*d)), pr, cr)
    return None
@DEBUG_WRAP
def _laplace_rule_sdiff(f, t, s):
    if f.is_Mul:
        pfac = [1]
        ofac = [1]
        for fac in Mul.make_args(f):
            if fac.is_polynomial(t):
                pfac.append(fac)
            else:
                ofac.append(fac)
        if len(pfac) > 1:
            pex = prod(pfac)
            pc = Poly(pex, t).all_coeffs()
            N = len(pc)
            if N > 1:
                oex = prod(ofac)
                r_, p_, c_ = _laplace_transform(oex, t, s, simplify=False)
                deri = [r_]
                d1 = False
                try:
                    d1 = -diff(deri[-1], s)
                except ValueError:
                    d1 = False
                if r_.has(LaplaceTransform):
                    for k in range(N - 1):
                        deri.append((-1) ** (k + 1) * Derivative(r_, s, k + 1))
                elif d1:
                    deri.append(d1)
                    for k in range(N - 2):
                        deri.append(-diff(deri[-1], s))
                if d1:
                    r = Add(*[pc[N - n - 1] * deri[n] for n in range(N)])
                    return (r, p_, c_)
    n = Wild('n', exclude=[t])
    g = Wild('g')
    if (ma1 := f.match(t ** n * g)):
        if ma1[n].is_integer and ma1[n].is_positive:
            r_, p_, c_ = _laplace_transform(ma1[g], t, s, simplify=False)
            return ((-1) ** ma1[n] * diff(r_, (s, ma1[n])), p_, c_)
    return None
@DEBUG_WRAP
def _laplace_expand(f, t, s):
    r = expand(f, deep=False)
    if r.is_Add:
        return _laplace_transform(r, t, s, simplify=False)
    r = expand_mul(f)
    if r.is_Add:
        return _laplace_transform(r, t, s, simplify=False)
    r = expand(f)
    if r.is_Add:
        return _laplace_transform(r, t, s, simplify=False)
    if r != f:
        return _laplace_transform(r, t, s, simplify=False)
    r = expand(expand_trig(f))
    if r.is_Add:
        return _laplace_transform(r, t, s, simplify=False)
    return None
@DEBUG_WRAP
def _laplace_apply_prog_rules(f, t, s):
    prog_rules = [_laplace_rule_heaviside, _laplace_rule_delta, _laplace_rule_timescale, _laplace_rule_exp, _laplace_rule_trig, _laplace_rule_diff, _laplace_rule_sdiff]
    for p_rule in prog_rules:
        if (L := p_rule(f, t, s)) is not None:
            return L
    return None
@DEBUG_WRAP
def _laplace_apply_simple_rules(f, t, s):
    simple_rules, t_, s_ = _laplace_build_rules()
    prep_old = ''
    prep_f = ''
    for t_dom, s_dom, check, plane, prep in simple_rules:
        if prep_old != prep:
            prep_f = prep(f.subs({t: t_}))
            prep_old = prep
        ma = prep_f.match(t_dom)
        if ma:
            try:
                c = check.xreplace(ma)
            except TypeError:
                continue
            if c == S.true:
                return (s_dom.xreplace(ma).subs({s_: s}), plane.xreplace(ma), S.true)
    return None
@DEBUG_WRAP
def _piecewise_to_heaviside(f, t):
    if not t.is_real:
        r = Dummy('r', real=True)
        return _piecewise_to_heaviside(f.xreplace({t: r}), r).xreplace({r: t})
    x = piecewise_exclusive(f)
    r = []
    for fn, cond in x.args:
        if isinstance(cond, Relational) and t in cond.args:
            if isinstance(cond, (Eq, Ne)):
                return f
            else:
                r.append(Heaviside(cond.gts - cond.lts) * fn)
        elif isinstance(cond, Or) and len(cond.args) == 2:
            for c2 in cond.args:
                if c2.lhs == t:
                    r.append(Heaviside(c2.gts - c2.lts) * fn)
                else:
                    return f
        elif isinstance(cond, And) and len(cond.args) == 2:
            c0, c1 = cond.args
            if c0.lhs == t and c1.lhs == t:
                if '>' in c0.rel_op:
                    c0, c1 = (c1, c0)
                r.append((Heaviside(c1.gts - c1.lts) - Heaviside(c0.lts - c0.gts)) * fn)
            else:
                return f
        else:
            return f
    return Add(*r)
@DEBUG_WRAP
def _laplace_transform(fn, t_, s_, *, simplify):
    terms_t = Add.make_args(fn)
    terms_s = []
    terms = []
    planes = []
    conditions = []
    for ff in terms_t:
        k, ft = ff.as_independent(t_, as_Add=False)
        if ft.has(SingularityFunction):
            _terms = Add.make_args(ft.rewrite(Heaviside))
            for _term in _terms:
                k1, f1 = _term.as_independent(t_, as_Add=False)
                terms.append((k * k1, f1))
        elif ft.func == Piecewise and (not ft.has(DiracDelta(t_))):
            _terms = Add.make_args(_piecewise_to_heaviside(ft, t_))
            for _term in _terms:
                k1, f1 = _term.as_independent(t_, as_Add=False)
                terms.append((k * k1, f1))
        else:
            terms.append((k, ft))
    for k, ft in terms:
        if ft.has(SingularityFunction):
            r = (LaplaceTransform(ft, t_, s_), S.NegativeInfinity, True)
        else:
            if ft.has(Heaviside(t_)) and (not ft.has(DiracDelta(t_))):
                ft = ft.subs(Heaviside(t_), 1)
            if (r := _laplace_apply_simple_rules(ft, t_, s_)) is not None or (r := _laplace_apply_prog_rules(ft, t_, s_)) is not None or (r := _laplace_expand(ft, t_, s_)) is not None:
                pass
            elif any((undef.has(t_) for undef in ft.atoms(AppliedUndef))):
                r = (LaplaceTransform(ft, t_, s_), S.NegativeInfinity, True)
            elif (r := _laplace_transform_integration(ft, t_, s_, simplify=simplify)) is not None:
                pass
            else:
                r = (LaplaceTransform(ft, t_, s_), S.NegativeInfinity, True)
        ri_, pi_, ci_ = r
        terms_s.append(k * ri_)
        planes.append(pi_)
        conditions.append(ci_)
    result = Add(*terms_s)
    if simplify:
        result = result.simplify(doit=False)
    plane = Max(*planes)
    condition = And(*conditions)
    return (result, plane, condition)
@DEBUG_WRAP
def _inverse_laplace_transform_integration(F, s, t_, plane, *, simplify):
    from sympy.integrals.meijerint import meijerint_inversion, _get_coeff_exp
    from sympy.integrals.transforms import inverse_mellin_transform
    t = Dummy('t', real=True)

    def pw_simp(*args):
        if len(args) != 3:
            return Piecewise(*args)
        arg = args[2].args[0].argument
        coeff, exponent = _get_coeff_exp(arg, t)
        e1 = args[0].args[0]
        e2 = args[1].args[0]
        return Heaviside(1 / Abs(coeff) - t ** exponent) * e1 + Heaviside(t ** exponent - 1 / Abs(coeff)) * e2
    if F.is_rational_function(s):
        F = F.apart(s)
    if F.is_Add:
        f = Add(*[_inverse_laplace_transform_integration(X, s, t, plane, simplify) for X in F.args])
        return (_simplify(f.subs(t, t_), simplify), True)
    try:
        f, cond = inverse_mellin_transform(F, s, exp(-t), (None, S.Infinity), needeval=True, noconds=False)
    except IntegralTransformError:
        f = None
    if f is None:
        f = meijerint_inversion(F, s, t)
        if f is None:
            return None
        if f.is_Piecewise:
            f, cond = f.args[0]
            if f.has(Integral):
                return None
        else:
            cond = S.true
        f = f.replace(Piecewise, pw_simp)
    if f.is_Piecewise:
        return (f.subs(t, t_), cond)
    u = Dummy('u')

    def simp_heaviside(arg, H0=S.Half):
        a = arg.subs(exp(-t), u)
        if a.has(t):
            return Heaviside(arg, H0)
        from sympy.solvers.inequalities import _solve_inequality
        rel = _solve_inequality(a > 0, u)
        if rel.lts == u:
            k = log(rel.gts)
            return Heaviside(t + k, H0)
        else:
            k = log(rel.lts)
            return Heaviside(-(t + k), H0)
    f = f.replace(Heaviside, simp_heaviside)

    def simp_exp(arg):
        return expand_complex(exp(arg))
    f = f.replace(exp, simp_exp)
    return (_simplify(f.subs(t, t_), simplify), cond)
@DEBUG_WRAP
def _complete_the_square_in_denom(f, s):
    from sympy.simplify.radsimp import fraction
    [n, d] = fraction(f)
    if d.is_polynomial(s):
        cf = d.as_poly(s).all_coeffs()
        if len(cf) == 3:
            a, b, c = cf
            d = a * ((s + b / (2 * a)) ** 2 + c / a - (b / (2 * a)) ** 2)
    return n / d
@DEBUG_WRAP
def _inverse_laplace_apply_simple_rules(f, s, t):
    if f == 1:
        _debug('     rule: 1 o---o DiracDelta()')
        return (DiracDelta(t), S.true)
    _ILT_rules, s_, t_ = _inverse_laplace_build_rules()
    _prep = ''
    fsubs = f.subs({s: s_})
    for s_dom, t_dom, check, prep, fac in _ILT_rules:
        if _prep != (prep, fac):
            _F = prep(fsubs * fac)
            _prep = (prep, fac)
        ma = _F.match(s_dom)
        if ma:
            c = check
            if c is not S.true:
                args = [x.xreplace(ma) for x in c[0]]
                c = c[1](*args)
            if c == S.true:
                return (Heaviside(t) * t_dom.xreplace(ma).subs({t_: t}), S.true)
    return None
@DEBUG_WRAP
def _inverse_laplace_diff(f, s, t, plane):
    a = Wild('a', exclude=[s])
    n = Wild('n', exclude=[s])
    g = Wild('g')
    ma = f.match(a * Derivative(g, (s, n)))
    if ma and ma[n].is_integer:
        _debug('     rule: t**n*f(t) o---o (-1)**n*diff(F(s), s, n)')
        r, c = _inverse_laplace_transform(ma[g], s, t, plane, simplify=False, dorational=False)
        return ((-t) ** ma[n] * r, c)
    return None
@DEBUG_WRAP
def _inverse_laplace_time_shift(F, s, t, plane):
    a = Wild('a', exclude=[s])
    g = Wild('g')
    if not F.has(s):
        return (F * DiracDelta(t), S.true)
    if not F.has(exp):
        return None
    ma1 = F.match(exp(a * s))
    if ma1:
        if ma1[a].is_negative:
            _debug('     rule: exp(-a*s) o---o DiracDelta(t-a)')
            return (DiracDelta(t + ma1[a]), S.true)
        else:
            return (InverseLaplaceTransform(F, s, t, plane), S.true)
    ma1 = F.match(exp(a * s) * g)
    if ma1:
        if ma1[a].is_negative:
            _debug('     rule: exp(-a*s)*F(s) o---o Heaviside(t-a)*f(t-a)')
            return _inverse_laplace_transform(ma1[g], s, t + ma1[a], plane, simplify=False, dorational=True)
        else:
            return (InverseLaplaceTransform(F, s, t, plane), S.true)
    return None
@DEBUG_WRAP
def _inverse_laplace_freq_shift(F, s, t, plane):
    if not F.has(s):
        return (F * DiracDelta(t), S.true)
    if len((args := F.args)) == 1:
        a = Wild('a', exclude=[s])
        if (ma := args[0].match(s - a)) and re(ma[a]).is_positive:
            _debug('     rule: F(s-a) o---o exp(-a*t)*f(t)')
            return (exp(-ma[a] * t) * InverseLaplaceTransform(F.func(s), s, t, plane), S.true)
    return None
@DEBUG_WRAP
def _inverse_laplace_time_diff(F, s, t, plane):
    n = Wild('n', exclude=[s])
    g = Wild('g')
    ma1 = F.match(s ** n * g)
    if ma1 and ma1[n].is_integer and ma1[n].is_positive:
        _debug('     rule: s**n*F(s) o---o diff(f(t), t, n)')
        r, c = _inverse_laplace_transform(ma1[g], s, t, plane, simplify=False, dorational=True)
        r = r.replace(Heaviside(t), 1)
        if r.has(InverseLaplaceTransform):
            return (diff(r, t, ma1[n]), c)
        else:
            return (Heaviside(t) * diff(r, t, ma1[n]), c)
    return None
@DEBUG_WRAP
def _inverse_laplace_irrational(fn, s, t, plane):
    a = Wild('a', exclude=[s])
    b = Wild('b', exclude=[s])
    m = Wild('m', exclude=[s])
    n = Wild('n', exclude=[s])
    result = None
    condition = S.true
    fa = fn.as_ordered_factors()
    ma = [x.match((a * s ** m + b) ** n) for x in fa]
    if None in ma:
        return None
    constants = S.One
    zeros = []
    poles = []
    rest = []
    for term in ma:
        if term[a] == 0:
            constants = constants * term
        elif term[n].is_positive:
            zeros.append(term)
        elif term[n].is_negative:
            poles.append(term)
        else:
            rest.append(term)
    poles = sorted(poles, key=lambda x: (x[n], x[b] != 0, x[b]))
    zeros = sorted(zeros, key=lambda x: (x[n], x[b] != 0, x[b]))
    if len(rest) != 0:
        return None
    if len(poles) == 1 and len(zeros) == 0:
        if poles[0][n] == -1 and poles[0][m] == S.Half:
            a_ = poles[0][b] / poles[0][a]
            k_ = 1 / poles[0][a] * constants
            if a_.is_positive:
                result = k_ / sqrt(pi) / sqrt(t) - k_ * a_ * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t))
                _debug('     rule 5.3.4')
        elif poles[0][n] == -2 and poles[0][m] == S.Half:
            a_sq = poles[0][b] / poles[0][a]
            a_ = a_sq ** 2
            k_ = 1 / poles[0][a] ** 2 * constants
            if a_sq.is_positive:
                result = k_ * (1 - 2 / sqrt(pi) * sqrt(a_) * sqrt(t) + (1 - 2 * a_ * t) * exp(a_ * t) * (erf(sqrt(a_) * sqrt(t)) - 1))
                _debug('     rule 5.3.10')
        elif poles[0][n] == -3 and poles[0][m] == S.Half:
            a_ = poles[0][b] / poles[0][a]
            k_ = 1 / poles[0][a] ** 3 * constants
            if a_.is_positive:
                result = k_ * (2 / sqrt(pi) * (a_ ** 2 * t + 1) * sqrt(t) - a_ * t * exp(a_ ** 2 * t) * (2 * a_ ** 2 * t + 3) * erfc(a_ * sqrt(t)))
                _debug('     rule 5.3.13')
        elif poles[0][n] == -4 and poles[0][m] == S.Half:
            a_ = poles[0][b] / poles[0][a]
            k_ = 1 / poles[0][a] ** 4 * constants / 3
            if a_.is_positive:
                result = k_ * (t * (4 * a_ ** 4 * t ** 2 + 12 * a_ ** 2 * t + 3) * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 2 / sqrt(pi) * a_ ** 3 * t ** (S(5) / 2) * (2 * a_ ** 2 * t + 5))
                _debug('     rule 5.3.16')
        elif poles[0][n] == -S.Half and poles[0][m] == 2:
            a_ = sqrt(poles[0][b] / poles[0][a])
            k_ = 1 / sqrt(poles[0][a]) * constants
            result = k_ * besselj(0, a_ * t)
            _debug('     rule 5.3.35/44')
    elif len(poles) == 1 and len(zeros) == 1:
        if poles[0][n] == -3 and poles[0][m] == S.Half and (zeros[0][n] == S.Half) and (zeros[0][b] == 0):
            a_ = poles[0][b]
            k_ = sqrt(zeros[0][a]) / poles[0][a] * constants
            result = k_ * (2 * a_ ** 4 * t ** 2 + 5 * a_ ** 2 * t + 1) * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 2 / sqrt(pi) * a_ * (a_ ** 2 * t + 2) * sqrt(t)
            _debug('     rule 5.3.14')
        if poles[0][n] == -1 and poles[0][m] == 1 and (zeros[0][n] == S.Half) and (zeros[0][m] == 1):
            a_ = zeros[0][b] / zeros[0][a]
            b_ = poles[0][b] / poles[0][a]
            k_ = sqrt(zeros[0][a]) / poles[0][a] * constants
            result = k_ * (exp(-a_ * t) / sqrt(t) / sqrt(pi) + sqrt(a_ - b_) * exp(-b_ * t) * erf(sqrt(a_ - b_) * sqrt(t)))
            _debug('     rule 5.3.22')
    elif len(poles) == 2 and len(zeros) == 0:
        if poles[0][n] == -1 and poles[0][m] == 1 and (poles[1][n] == -S.Half) and (poles[1][m] == 1) and (poles[1][b] == 0):
            a_ = -poles[0][b] / poles[0][a]
            k_ = 1 / sqrt(poles[1][a]) / poles[0][a] * constants
            if a_.is_positive:
                result = k_ / sqrt(a_) * exp(a_ * t) * erf(sqrt(a_) * sqrt(t))
                _debug('     rule 5.3.1')
        elif poles[0][n] == -1 and poles[0][m] == 1 and (poles[0][b] == 0) and (poles[1][n] == -1) and (poles[1][m] == S.Half):
            a_ = poles[1][b] / poles[1][a]
            k_ = 1 / poles[0][a] / poles[1][a] / a_ * constants
            if a_.is_positive:
                result = k_ * (1 - exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)))
                _debug('     rule 5.3.5')
        elif poles[0][n] == -1 and poles[0][m] == S.Half and (poles[1][n] == -S.Half) and (poles[1][m] == 1) and (poles[1][b] == 0):
            a_ = poles[0][b] / poles[0][a]
            k_ = 1 / (poles[0][a] * sqrt(poles[1][a])) * constants
            if a_.is_positive:
                result = k_ * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t))
                _debug('     rule 5.3.7')
        elif poles[0][n] == -S(3) / 2 and poles[0][m] == 1 and (poles[0][b] == 0) and (poles[1][n] == -1) and (poles[1][m] == S.Half):
            a_ = poles[1][b] / poles[1][a]
            k_ = 1 / (poles[0][a] ** (S(3) / 2) * poles[1][a]) / a_ ** 2 * constants
            if a_.is_positive:
                result = k_ * (2 / sqrt(pi) * a_ * sqrt(t) + exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 1)
                _debug('     rule 5.3.8')
        elif poles[0][n] == -2 and poles[0][m] == S.Half and (poles[1][n] == -1) and (poles[1][m] == 1) and (poles[1][b] == 0):
            a_sq = poles[0][b] / poles[0][a]
            a_ = a_sq ** 2
            k_ = 1 / poles[0][a] ** 2 / poles[1][a] * constants
            if a_sq.is_positive:
                result = k_ * (1 / a_ + (2 * t - 1 / a_) * exp(a_ * t) * erfc(sqrt(a_) * sqrt(t)) - 2 / sqrt(pi) / sqrt(a_) * sqrt(t))
                _debug('     rule 5.3.11')
        elif poles[0][n] == -2 and poles[0][m] == S.Half and (poles[1][n] == -S.Half) and (poles[1][m] == 1) and (poles[1][b] == 0):
            a_ = poles[0][b] / poles[0][a]
            k_ = 1 / poles[0][a] ** 2 / sqrt(poles[1][a]) * constants
            if a_.is_positive:
                result = k_ * (2 / sqrt(pi) * sqrt(t) - 2 * a_ * t * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)))
                _debug('     rule 5.3.12')
        elif poles[0][n] == -3 and poles[0][m] == S.Half and (poles[1][n] == -S.Half) and (poles[1][m] == 1) and (poles[1][b] == 0):
            a_ = poles[0][b]
            k_ = constants / sqrt(poles[1][a]) / poles[0][a]
            result = k_ * ((2 * a_ ** 2 * t + 1) * t * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 2 / sqrt(pi) * a_ * t ** (S(3) / 2))
            _debug('     rule 5.3.15')
        elif poles[0][n] == -1 and poles[0][m] == 1 and (poles[1][n] == -S.Half) and (poles[1][m] == 1):
            a_ = poles[0][b] / poles[0][a]
            b_ = poles[1][b] / poles[1][a]
            k_ = constants / sqrt(poles[1][a]) / poles[0][a]
            result = k_ * (1 / sqrt(b_ - a_) * exp(-a_ * t) * erf(sqrt(b_ - a_) * sqrt(t)))
            _debug('     rule 5.3.23')
    elif len(poles) == 2 and len(zeros) == 1:
        if poles[0][n] == -1 and poles[0][m] == 1 and (poles[1][n] == -1) and (poles[1][m] == S.Half) and (zeros[0][n] == S.Half) and (zeros[0][m] == 1) and (zeros[0][b] == 0):
            a_sq = poles[1][b] / poles[1][a]
            a_ = a_sq ** 2
            b_ = -poles[0][b] / poles[0][a]
            k_ = sqrt(zeros[0][a]) / poles[0][a] / poles[1][a] / (a_ - b_) * constants
            if a_sq.is_positive and b_.is_positive:
                result = k_ * (a_ * exp(a_ * t) * erfc(sqrt(a_) * sqrt(t)) + sqrt(a_) * sqrt(b_) * exp(b_ * t) * erfc(sqrt(b_) * sqrt(t)) - b_ * exp(b_ * t))
                _debug('     rule 5.3.6')
        elif poles[0][n] == -1 and poles[0][m] == 1 and (poles[0][b] == 0) and (poles[1][n] == -1) and (poles[1][m] == S.Half) and (zeros[0][n] == 1) and (zeros[0][m] == S.Half):
            a_num = zeros[0][b] / zeros[0][a]
            a_ = poles[1][b] / poles[1][a]
            if a_ + a_num == 0:
                k_ = zeros[0][a] / poles[0][a] / poles[1][a] * constants
                result = k_ * (2 * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 1)
                _debug('     rule 5.3.17')
        elif poles[1][n] == -1 and poles[1][m] == 1 and (poles[1][b] == 0) and (poles[0][n] == -2) and (poles[0][m] == S.Half) and (zeros[0][n] == 2) and (zeros[0][m] == S.Half):
            a_num = zeros[0][b] / zeros[0][a]
            a_ = poles[0][b] / poles[0][a]
            if a_ + a_num == 0:
                k_ = zeros[0][a] ** 2 / poles[1][a] / poles[0][a] ** 2 * constants
                result = k_ * (1 + 8 * a_ ** 2 * t * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 8 / sqrt(pi) * a_ * sqrt(t))
                _debug('     rule 5.3.18')
        elif poles[1][n] == -1 and poles[1][m] == 1 and (poles[1][b] == 0) and (poles[0][n] == -3) and (poles[0][m] == S.Half) and (zeros[0][n] == 3) and (zeros[0][m] == S.Half):
            a_num = zeros[0][b] / zeros[0][a]
            a_ = poles[0][b] / poles[0][a]
            if a_ + a_num == 0:
                k_ = zeros[0][a] ** 3 / poles[1][a] / poles[0][a] ** 3 * constants
                result = k_ * (2 * (8 * a_ ** 4 * t ** 2 + 8 * a_ ** 2 * t + 1) * exp(a_ ** 2 * t) * erfc(a_ * sqrt(t)) - 8 / sqrt(pi) * a_ * sqrt(t) * (2 * a_ ** 2 * t + 1) - 1)
                _debug('     rule 5.3.19')
    elif len(poles) == 3 and len(zeros) == 0:
        if poles[0][n] == -1 and poles[0][b] == 0 and (poles[0][m] == 1) and (poles[1][n] == -1) and (poles[1][m] == 1) and (poles[2][n] == -S.Half) and (poles[2][m] == 1):
            a_ = -poles[1][b] / poles[1][a]
            k_ = 1 / poles[0][a] / poles[1][a] / sqrt(poles[2][a]) * constants
            if a_.is_positive:
                result = k_ * (a_ ** (-S(3) / 2) * exp(a_ * t) * erf(sqrt(a_) * sqrt(t)) - 2 / a_ / sqrt(pi) * sqrt(t))
                _debug('     rule 5.3.2')
        elif poles[0][n] == -1 and poles[0][m] == 1 and (poles[1][n] == -1) and (poles[1][m] == S.Half) and (poles[2][n] == -S.Half) and (poles[2][m] == 1) and (poles[2][b] == 0):
            a_sq = poles[1][b] / poles[1][a]
            a_ = a_sq ** 2
            b_ = -poles[0][b] / poles[0][a]
            k_ = 1 / poles[0][a] / poles[1][a] / sqrt(poles[2][a]) / (sqrt(b_) * (a_ - b_))
            if a_sq.is_positive and b_.is_positive:
                result = k_ * (sqrt(b_) * exp(a_ * t) * erfc(sqrt(a_) * sqrt(t)) + sqrt(a_) * exp(b_ * t) * erf(sqrt(b_) * sqrt(t)) - sqrt(b_) * exp(b_ * t))
                _debug('     rule 5.3.9')
    if result is None:
        return None
    else:
        return (Heaviside(t) * result, condition)
@DEBUG_WRAP
def _inverse_laplace_early_prog_rules(F, s, t, plane):
    prog_rules = [_inverse_laplace_irrational]
    for p_rule in prog_rules:
        if (r := p_rule(F, s, t, plane)) is not None:
            return r
    return None
@DEBUG_WRAP
def _inverse_laplace_apply_prog_rules(F, s, t, plane):
    prog_rules = [_inverse_laplace_time_shift, _inverse_laplace_freq_shift, _inverse_laplace_time_diff, _inverse_laplace_diff, _inverse_laplace_irrational]
    for p_rule in prog_rules:
        if (r := p_rule(F, s, t, plane)) is not None:
            return r
    return None
@DEBUG_WRAP
def _inverse_laplace_expand(fn, s, t, plane):
    if fn.is_Add:
        return None
    r = expand(fn, deep=False)
    if r.is_Add:
        return _inverse_laplace_transform(r, s, t, plane, simplify=False, dorational=True)
    r = expand_mul(fn)
    if r.is_Add:
        return _inverse_laplace_transform(r, s, t, plane, simplify=False, dorational=True)
    r = expand(fn)
    if r.is_Add:
        return _inverse_laplace_transform(r, s, t, plane, simplify=False, dorational=True)
    if fn.is_rational_function(s):
        r = fn.apart(s).doit()
    if r.is_Add:
        return _inverse_laplace_transform(r, s, t, plane, simplify=False, dorational=True)
    return None
@DEBUG_WRAP
def _inverse_laplace_rational(fn, s, t, plane, *, simplify):
    x_ = symbols('x_')
    f = fn.apart(s)
    terms = Add.make_args(f)
    terms_t = []
    conditions = [S.true]
    for term in terms:
        [n, d] = term.as_numer_denom()
        dc = d.as_poly(s).all_coeffs()
        dc_lead = dc[0]
        dc = [x / dc_lead for x in dc]
        nc = [x / dc_lead for x in n.as_poly(s).all_coeffs()]
        if len(dc) == 1:
            N = len(nc) - 1
            for c in enumerate(nc):
                r = c[1] * DiracDelta(t, N - c[0])
                terms_t.append(r)
        elif len(dc) == 2:
            r = nc[0] * exp(-dc[1] * t)
            terms_t.append(Heaviside(t) * r)
        elif len(dc) == 3:
            a = dc[1] / 2
            b = (dc[2] - a ** 2).factor()
            if len(nc) == 1:
                nc = [S.Zero] + nc
            l, m = tuple(nc)
            if b == 0:
                r = (m * t + l * (1 - a * t)) * exp(-a * t)
            else:
                hyp = False
                if b.is_negative:
                    b = -b
                    hyp = True
                b2 = list(roots(x_ ** 2 - b, x_).keys())[0]
                bs = sqrt(b).simplify()
                if hyp:
                    r = l * exp(-a * t) * cosh(b2 * t) + (m - a * l) / bs * exp(-a * t) * sinh(bs * t)
                else:
                    r = l * exp(-a * t) * cos(b2 * t) + (m - a * l) / bs * exp(-a * t) * sin(bs * t)
            terms_t.append(Heaviside(t) * r)
        else:
            ft, cond = _inverse_laplace_transform(term, s, t, plane, simplify=simplify, dorational=False)
            terms_t.append(ft)
            conditions.append(cond)
    result = Add(*terms_t)
    if simplify:
        result = result.simplify(doit=False)
    return (result, And(*conditions))
@DEBUG_WRAP
def _inverse_laplace_transform(fn, s_, t_, plane, *, simplify, dorational):
    terms = Add.make_args(fn)
    terms_t = []
    conditions = []
    for term in terms:
        if term.has(exp):
            term = term.subs(s_, -s_).together().subs(s_, -s_)
        k, f = term.as_independent(s_, as_Add=False)
        if dorational and term.is_rational_function(s_) and ((r := _inverse_laplace_rational(f, s_, t_, plane, simplify=simplify)) is not None) or (r := _inverse_laplace_apply_simple_rules(f, s_, t_)) is not None or (r := _inverse_laplace_early_prog_rules(f, s_, t_, plane)) is not None or ((r := _inverse_laplace_expand(f, s_, t_, plane)) is not None) or ((r := _inverse_laplace_apply_prog_rules(f, s_, t_, plane)) is not None):
            pass
        elif any((undef.has(s_) for undef in f.atoms(AppliedUndef))):
            r = (InverseLaplaceTransform(f, s_, t_, plane), S.true)
        elif (r := _inverse_laplace_transform_integration(f, s_, t_, plane, simplify=simplify)) is not None:
            pass
        else:
            r = (InverseLaplaceTransform(f, s_, t_, plane), S.true)
        ri_, ci_ = r
        terms_t.append(k * ri_)
        conditions.append(ci_)
    result = Add(*terms_t)
    if simplify:
        result = result.simplify(doit=False)
    condition = And(*conditions)
    return (result, condition)
#: sympy.integrals.manualintegrate
from sympy.integrals.manualintegrate import DontKnowRule
from sympy.integrals.manualintegrate import RewriteRule
from sympy.strategies.core import condition as condition
from sympy.utilities.misc import debug as debug
from sympy.integrals.manualintegrate import integral_steps
def rewriter(condition, rewrite):

    def _rewriter(integral):
        integrand, symbol = integral
        debug('Integral: {} is rewritten with {} on symbol: {}'.format(integrand, rewrite, symbol))
        if condition(*integral):
            rewritten = rewrite(*integral)
            if rewritten != integrand:
                substep = integral_steps(rewritten, symbol)
                if not isinstance(substep, DontKnowRule) and substep:
                    return RewriteRule(integrand, symbol, rewritten, substep)
    return _rewriter
def proxy_rewriter(condition, rewrite):

    def _proxy_rewriter(criteria):
        criteria, integral = criteria
        integrand, symbol = integral
        debug('Integral: {} is rewritten with {} on symbol: {} and criteria: {}'.format(integrand, rewrite, symbol, criteria))
        args = criteria + list(integral)
        if condition(*args):
            rewritten = rewrite(*args)
            if rewritten != integrand:
                return RewriteRule(integrand, symbol, rewritten, integral_steps(rewritten, symbol))
    return _proxy_rewriter
def multiplexer(conditions):

    def multiplexer_rl(expr):
        for key, rule in conditions.items():
            if key(expr):
                return rule(expr)
    return multiplexer_rl
def uncurry(func):

    def uncurry_rl(args):
        return func(*args)
    return uncurry_rl
def trig_rewriter(rewrite):

    def trig_rewriter_rl(args):
        a, b, m, n, integrand, symbol = args
        rewritten = rewrite(a, b, m, n, integrand, symbol)
        if rewritten != integrand:
            return RewriteRule(integrand, symbol, rewritten, integral_steps(rewritten, symbol))
    return trig_rewriter_rl
#: sympy.integrals.risch
from sympy.core.symbol import Dummy as Dummy
from sympy.polys.polytools import Poly as Poly
from sympy.utilities.iterables import numbered_symbols as numbered_symbols
def DifferentialExtension__reset(self):
    self.t = self.x
    self.T = [self.x]
    self.D = [Poly(1, self.x)]
    self.level = -1
    self.exts = [None]
    self.extargs = [None]
    if self.dummy:
        self.ts = numbered_symbols('t', cls=Dummy)
    else:
        self.ts = numbered_symbols('t')
    self.backsubs = []
    self.Tfuncs = []
    self.newf = self.f
#: sympy.interactive.traversal
from sympy.core.basic import Basic as Basic
from sympy.printing.pretty.pretty import pretty_print as pprint
import random as random
def interactive_traversal(expr):
    RED, BRED = ('\x1b[0;31m', '\x1b[1;31m')
    GREEN, BGREEN = ('\x1b[0;32m', '\x1b[1;32m')
    YELLOW, BYELLOW = ('\x1b[0;33m', '\x1b[1;33m')
    BLUE, BBLUE = ('\x1b[0;34m', '\x1b[1;34m')
    MAGENTA, BMAGENTA = ('\x1b[0;35m', '\x1b[1;35m')
    CYAN, BCYAN = ('\x1b[0;36m', '\x1b[1;36m')
    END = '\x1b[0m'

    def cprint(*args):
        print(''.join(map(str, args)) + END)

    def _interactive_traversal(expr, stage):
        if stage > 0:
            print()
        cprint('Current expression (stage ', BYELLOW, stage, END, '):')
        print(BCYAN)
        pprint(expr)
        print(END)
        if isinstance(expr, Basic):
            if expr.is_Add:
                args = expr.as_ordered_terms()
            elif expr.is_Mul:
                args = expr.as_ordered_factors()
            else:
                args = expr.args
        elif hasattr(expr, '__iter__'):
            args = list(expr)
        else:
            return expr
        n_args = len(args)
        if not n_args:
            return expr
        for i, arg in enumerate(args):
            cprint(GREEN, '[', BGREEN, i, GREEN, '] ', BLUE, type(arg), END)
            pprint(arg)
            print()
        if n_args == 1:
            choices = '0'
        else:
            choices = '0-%d' % (n_args - 1)
        try:
            choice = input('Your choice [%s,f,l,r,d,?]: ' % choices)
        except EOFError:
            result = expr
            print()
        else:
            if choice == '?':
                cprint(RED, '%s - select subexpression with the given index' % choices)
                cprint(RED, 'f - select the first subexpression')
                cprint(RED, 'l - select the last subexpression')
                cprint(RED, 'r - select a random subexpression')
                cprint(RED, 'd - done\n')
                result = _interactive_traversal(expr, stage)
            elif choice in ('d', ''):
                result = expr
            elif choice == 'f':
                result = _interactive_traversal(args[0], stage + 1)
            elif choice == 'l':
                result = _interactive_traversal(args[-1], stage + 1)
            elif choice == 'r':
                result = _interactive_traversal(random.choice(args), stage + 1)
            else:
                try:
                    choice = int(choice)
                except ValueError:
                    cprint(BRED, 'Choice must be a number in %s range\n' % choices)
                    result = _interactive_traversal(expr, stage)
                else:
                    if choice < 0 or choice >= n_args:
                        cprint(BRED, 'Choice must be in %s range\n' % choices)
                        result = _interactive_traversal(expr, stage)
                    else:
                        result = _interactive_traversal(args[choice], stage + 1)
        return result
    return _interactive_traversal(expr, 0)
#: sympy.logic.algorithms.dpll#rest
def dpll_int_repr(clauses, symbols, model):
    P, value = find_unit_clause_int_repr(clauses, model)
    while P:
        model.update({P: value})
        symbols.remove(P)
        if not value:
            P = -P
        clauses = unit_propagate_int_repr(clauses, P)
        P, value = find_unit_clause_int_repr(clauses, model)
    P, value = find_pure_symbol_int_repr(symbols, clauses)
    while P:
        model.update({P: value})
        symbols.remove(P)
        if not value:
            P = -P
        clauses = unit_propagate_int_repr(clauses, P)
        P, value = find_pure_symbol_int_repr(symbols, clauses)
    unknown_clauses = []
    for c in clauses:
        val = pl_true_int_repr(c, model)
        if val is False:
            return False
        if val is not True:
            unknown_clauses.append(c)
    if not unknown_clauses:
        return model
    P = symbols.pop()
    model_copy = model.copy()
    model.update({P: True})
    model_copy.update({P: False})
    symbols_copy = symbols.copy()
    return dpll_int_repr(unit_propagate_int_repr(unknown_clauses, P), symbols, model) or dpll_int_repr(unit_propagate_int_repr(unknown_clauses, -P), symbols_copy, model_copy)
def pl_true_int_repr(clause, model={}):
    result = False
    for lit in clause:
        if lit < 0:
            p = model.get(-lit)
            if p is not None:
                p = not p
        else:
            p = model.get(lit)
        if p is True:
            return True
        elif p is None:
            result = None
    return result
def unit_propagate_int_repr(clauses, s):
    negated = {-s}
    return [clause - negated for clause in clauses if s not in clause]
def find_pure_symbol_int_repr(symbols, unknown_clauses):
    all_symbols = set().union(*unknown_clauses)
    found_pos = all_symbols.intersection(symbols)
    found_neg = all_symbols.intersection([-s for s in symbols])
    for p in found_pos:
        if -p not in found_neg:
            return (p, True)
    for p in found_neg:
        if -p not in found_pos:
            return (-p, False)
    return (None, None)
def find_unit_clause_int_repr(clauses, model):
    bound = set(model) | {-sym for sym in model}
    for clause in clauses:
        unbound = clause - bound
        if len(unbound) == 1:
            p = unbound.pop()
            if p < 0:
                return (-p, False)
            else:
                return (p, True)
    return (None, None)
#: sympy.logic.algorithms.lra_theory
from sympy.core.add import Add as Add
from sympy.core.relational import Equality as Eq
from sympy.logic.algorithms.lra_theory import LRARational
from sympy.core.mul import Mul as Mul
from sympy.core.relational import Unequality as Ne
from sympy.logic.algorithms.lra_theory import Q
from sympy.core.sympify import sympify as sympify
ALLOWED_PRED = {Q.eq, Q.gt, Q.lt, Q.le, Q.ge}
HANDLE_NEGATION = True
def _sep_const_coeff(expr):
    if isinstance(expr, Add):
        return (expr, sympify(1))
    if isinstance(expr, Mul):
        coeffs = expr.args
    else:
        coeffs = [expr]
    var, const = ([], [])
    for c in coeffs:
        c = sympify(c)
        if len(c.free_symbols) == 0:
            const.append(c)
        else:
            var.append(c)
    return (Mul(*var), Mul(*const))
def _list_terms(expr):
    if not isinstance(expr, Add):
        return [expr]
    return expr.args
def _sep_const_terms(expr):
    if isinstance(expr, Add):
        terms = expr.args
    else:
        terms = [expr]
    var, const = ([], [])
    for t in terms:
        if len(t.free_symbols) == 0:
            const.append(t)
        else:
            var.append(t)
    return (sum(var), sum(const))
def _eval_binrel(binrel):
    if not (len(binrel.lhs.free_symbols) == 0 and len(binrel.rhs.free_symbols) == 0):
        return binrel
    if binrel.function == Q.lt:
        res = binrel.lhs < binrel.rhs
    elif binrel.function == Q.gt:
        res = binrel.lhs > binrel.rhs
    elif binrel.function == Q.le:
        res = binrel.lhs <= binrel.rhs
    elif binrel.function == Q.ge:
        res = binrel.lhs >= binrel.rhs
    elif binrel.function == Q.eq:
        res = Eq(binrel.lhs, binrel.rhs)
    elif binrel.function == Q.ne:
        res = Ne(binrel.lhs, binrel.rhs)
    if res == True or res == False:
        return res
    else:
        return None
class Boundary:

    def __init__(self, var, const, upper, equality, strict=None):
        if not equality in [True, False]:
            assert equality in [True, False]
        self.var = var
        if isinstance(const, tuple):
            s = const[1] != 0
            if strict:
                assert s == strict
            self.bound = const[0]
            self.strict = s
        else:
            self.bound = const
            self.strict = strict
        self.upper = upper if not equality else None
        self.equality = equality
        self.strict = strict
        assert self.strict is not None

    @staticmethod
    def from_upper(var):
        neg = -1 if var.upper_from_neg else 1
        b = Boundary(var, var.upper[0], True, var.upper_from_eq, var.upper[1] != 0)
        if neg < 0:
            b = b.get_negated()
        return (b, neg)

    @staticmethod
    def from_lower(var):
        neg = -1 if var.lower_from_neg else 1
        b = Boundary(var, var.lower[0], False, var.lower_from_eq, var.lower[1] != 0)
        if neg < 0:
            b = b.get_negated()
        return (b, neg)

    def get_negated(self):
        return Boundary(self.var, self.bound, not self.upper, self.equality, not self.strict)

    def get_inequality(self):
        if self.equality:
            return Eq(self.var.var, self.bound)
        elif self.upper and self.strict:
            return self.var.var < self.bound
        elif not self.upper and self.strict:
            return self.var.var > self.bound
        elif self.upper:
            return self.var.var <= self.bound
        else:
            return self.var.var >= self.bound

    def __repr__(self):
        return repr('Boundary(' + repr(self.get_inequality()) + ')')

    def __eq__(self, other):
        other = (other.var, other.bound, other.strict, other.upper, other.equality)
        return (self.var, self.bound, self.strict, self.upper, self.equality) == other

    def __hash__(self):
        return hash((self.var, self.bound, self.strict, self.upper, self.equality))
class LRAVariable:

    def __init__(self, var):
        self.upper = LRARational(float('inf'), 0)
        self.upper_from_eq = False
        self.upper_from_neg = False
        self.lower = LRARational(-float('inf'), 0)
        self.lower_from_eq = False
        self.lower_from_neg = False
        self.assign = LRARational(0, 0)
        self.var = var
        self.col_idx = None

    def __repr__(self):
        return repr(self.var)

    def __eq__(self, other):
        if not isinstance(other, LRAVariable):
            return False
        return other.var == self.var

    def __hash__(self):
        return hash(self.var)
#: sympy.logic.boolalg#rest
from sympy.logic.boolalg import And
from sympy.logic.boolalg import Boolean
from sympy.logic.boolalg import BooleanFunction
from sympy.logic.boolalg import BooleanGates
from sympy.logic.boolalg import Xor
from sympy.logic.boolalg import _convert_to_varsANF
from sympy.logic.boolalg import _convert_to_varsPOS
from sympy.logic.boolalg import _convert_to_varsSOP
from sympy.logic.boolalg import _rem_redundancy
from sympy.logic.boolalg import _simplified_pairs
from sympy.logic.boolalg import _sop_form
from sympy.logic.boolalg import false
from sympy.utilities.iterables import ibin as ibin
from sympy.logic.boolalg import is_literal
from itertools import product as product
from sympy.core.sympify import sympify as sympify
def truth_table(expr, variables, input=True):
    variables = [sympify(v) for v in variables]
    expr = sympify(expr)
    if not isinstance(expr, BooleanFunction) and (not is_literal(expr)):
        return
    table = product((0, 1), repeat=len(variables))
    for term in table:
        value = expr.xreplace(dict(zip(variables, term)))
        if input:
            yield (list(term), value)
        else:
            yield value
def _input_to_binlist(inputlist, variables):
    binlist = []
    bits = len(variables)
    for val in inputlist:
        if isinstance(val, int):
            binlist.append(ibin(val, bits))
        elif isinstance(val, dict):
            nonspecvars = list(variables)
            for key in val.keys():
                nonspecvars.remove(key)
            for t in product((0, 1), repeat=len(nonspecvars)):
                d = dict(zip(nonspecvars, t))
                d.update(val)
                binlist.append([d[v] for v in variables])
        elif isinstance(val, (list, tuple)):
            if len(val) != bits:
                raise ValueError('Each term must contain {bits} bits as there are\n{bits} variables (or be an integer).'.format(bits=bits))
            binlist.append(list(val))
        else:
            raise TypeError('A term list can only contain lists, ints or dicts.')
    return binlist
def SOPform(variables, minterms, dontcares=None):
    if not minterms:
        return false
    variables = tuple(map(sympify, variables))
    minterms = _input_to_binlist(minterms, variables)
    dontcares = _input_to_binlist(dontcares or [], variables)
    for d in dontcares:
        if d in minterms:
            raise ValueError('%s in minterms is also in dontcares' % d)
    return _sop_form(variables, minterms, dontcares)
def POSform(variables, minterms, dontcares=None):
    if not minterms:
        return false
    variables = tuple(map(sympify, variables))
    minterms = _input_to_binlist(minterms, variables)
    dontcares = _input_to_binlist(dontcares or [], variables)
    for d in dontcares:
        if d in minterms:
            raise ValueError('%s in minterms is also in dontcares' % d)
    maxterms = []
    for t in product((0, 1), repeat=len(variables)):
        t = list(t)
        if t not in minterms and t not in dontcares:
            maxterms.append(t)
    new = _simplified_pairs(maxterms + dontcares)
    essential = _rem_redundancy(new, maxterms)
    return And(*[_convert_to_varsPOS(x, variables) for x in essential])
def ANFform(variables, truthvalues):
    n_vars = len(variables)
    n_values = len(truthvalues)
    if n_values != 2 ** n_vars:
        raise ValueError('The number of truth values must be equal to 2^%d, got %d' % (n_vars, n_values))
    variables = tuple(map(sympify, variables))
    coeffs = anf_coeffs(truthvalues)
    terms = []
    for i, t in enumerate(product((0, 1), repeat=n_vars)):
        if coeffs[i] == 1:
            terms.append(t)
    return Xor(*[_convert_to_varsANF(x, variables) for x in terms], remove_true=False)
def anf_coeffs(truthvalues):
    s = '{:b}'.format(len(truthvalues))
    n = len(s) - 1
    if len(truthvalues) != 2 ** n:
        raise ValueError('The number of truth values must be a power of two, got %d' % len(truthvalues))
    coeffs = [[v] for v in truthvalues]
    for i in range(n):
        tmp = []
        for j in range(2 ** (n - i - 1)):
            tmp.append(coeffs[2 * j] + list(map(lambda x, y: x ^ y, coeffs[2 * j], coeffs[2 * j + 1])))
        coeffs = tmp
    return coeffs[0]
def bool_minterm(k, variables):
    if isinstance(k, int):
        k = ibin(k, len(variables))
    variables = tuple(map(sympify, variables))
    return _convert_to_varsSOP(k, variables)
def bool_maxterm(k, variables):
    if isinstance(k, int):
        k = ibin(k, len(variables))
    variables = tuple(map(sympify, variables))
    return _convert_to_varsPOS(k, variables)
def bool_monomial(k, variables):
    if isinstance(k, int):
        k = ibin(k, len(variables))
    variables = tuple(map(sympify, variables))
    return _convert_to_varsANF(k, variables)
def gateinputcount(expr):
    if not isinstance(expr, Boolean):
        raise TypeError('Expression must be Boolean')
    if isinstance(expr, BooleanGates):
        return len(expr.args) + sum((gateinputcount(x) for x in expr.args))
    return 0
#: sympy.logic.inference#rest
from sympy.logic.boolalg import BooleanFunction as BooleanFunction
from sympy.logic.inference import satisfiable
from sympy.core.sympify import sympify as sympify
from sympy.logic.inference import valid
def pl_true(expr, model=None, deep=False):
    from sympy.core.symbol import Symbol
    boolean = (True, False)

    def _validate(expr):
        if isinstance(expr, Symbol) or expr in boolean:
            return True
        if not isinstance(expr, BooleanFunction):
            return False
        return all((_validate(arg) for arg in expr.args))
    if expr in boolean:
        return expr
    expr = sympify(expr)
    if not _validate(expr):
        raise ValueError('%s is not a valid boolean expression' % expr)
    if not model:
        model = {}
    model = {k: v for k, v in model.items() if v in boolean}
    result = expr.subs(model)
    if result in boolean:
        return bool(result)
    if deep:
        model = dict.fromkeys(result.atoms(), True)
        if pl_true(result, model):
            if valid(result):
                return True
        elif not satisfiable(result):
            return False
    return None
#: sympy.logic.utilities.dimacs
from pathlib import Path as Path
from sympy.logic.utilities.dimacs import load
def load_file(location):
    s = Path(location).read_text()
    return load(s)
#: sympy.matrices.common
from collections.abc import Iterable as Iterable
from sympy.matrices.common import MatrixArithmetic
from sympy.matrices.exceptions import ShapeError as ShapeError
from sympy.matrices.utilities import _dotprodsimp as _dotprodsimp
from sympy.matrices.utilities import _get_intermediate_simp_bool as _get_intermediate_simp_bool
from sympy.matrices.common import _matrixify
def MatrixArithmetic__multiply(self, other, dotprodsimp=None):
    isimpbool = _get_intermediate_simp_bool(False, dotprodsimp)
    other = _matrixify(other)
    if hasattr(other, 'shape') and len(other.shape) == 2 and (getattr(other, 'is_Matrix', True) or getattr(other, 'is_MatrixLike', True)):
        if self.shape[1] != other.shape[0]:
            raise ShapeError('Matrix size mismatch: %s * %s.' % (self.shape, other.shape))
    if getattr(other, 'is_Matrix', False):
        m = self._eval_matrix_mul(other)
        if isimpbool:
            return m._new(m.rows, m.cols, [_dotprodsimp(e) for e in m])
        return m
    if getattr(other, 'is_MatrixLike', False):
        return MatrixArithmetic._eval_matrix_mul(self, other)
    if not isinstance(other, Iterable):
        try:
            return self._eval_scalar_mul(other)
        except TypeError:
            pass
    return NotImplemented
def MatrixArithmetic__rmultiply(self, other, dotprodsimp=None):
    isimpbool = _get_intermediate_simp_bool(False, dotprodsimp)
    other = _matrixify(other)
    if hasattr(other, 'shape') and len(other.shape) == 2 and (getattr(other, 'is_Matrix', True) or getattr(other, 'is_MatrixLike', True)):
        if self.shape[0] != other.shape[1]:
            raise ShapeError('Matrix size mismatch.')
    if getattr(other, 'is_Matrix', False):
        m = self._eval_matrix_rmul(other)
        if isimpbool:
            return m._new(m.rows, m.cols, [_dotprodsimp(e) for e in m])
        return m
    if getattr(other, 'is_MatrixLike', False):
        return MatrixArithmetic._eval_matrix_rmul(self, other)
    if not isinstance(other, Iterable):
        try:
            return self._eval_scalar_rmul(other)
        except TypeError:
            pass
    return NotImplemented
def MatrixOperations__simplify(self, **kwargs):
    return self.applyfunc(lambda x: x.simplify(**kwargs))
#: sympy.matrices.dense
from sympy.core.symbol import Symbol as Symbol
from sympy.utilities.decorator import doctest_depends_on as doctest_depends_on
def list2numpy(l, dtype=object):
    from numpy import empty
    a = empty(len(l), dtype)
    for i, s in enumerate(l):
        a[i] = s
    return a
def matrix2numpy(m, dtype=object):
    from numpy import empty
    a = empty(m.shape, dtype)
    for i in range(m.rows):
        for j in range(m.cols):
            a[i, j] = m[i, j]
    return a
@doctest_depends_on(modules=('numpy',))
def symarray(prefix, shape, **kwargs):
    from numpy import empty, ndindex
    arr = empty(shape, dtype=object)
    for index in ndindex(shape):
        arr[index] = Symbol('%s_%s' % (prefix, '_'.join(map(str, index))), **kwargs)
    return arr
#: sympy.matrices.expressions.matexpr
from sympy.core.add import Add as Add
from sympy.matrices.expressions.matadd import MatAdd as MatAdd
from sympy.matrices.expressions.matmul import MatMul as MatMul
from sympy.matrices.expressions.matexpr import MatrixExpr
from sympy.core.mul import Mul as Mul
def get_postprocessor(cls):

    def _postprocessor(expr):
        mat_class = {Mul: MatMul, Add: MatAdd}[cls]
        nonmatrices = []
        matrices = []
        for term in expr.args:
            if isinstance(term, MatrixExpr):
                matrices.append(term)
            else:
                nonmatrices.append(term)
        if not matrices:
            return cls._from_args(nonmatrices)
        if nonmatrices:
            if cls == Mul:
                for i in range(len(matrices)):
                    if not matrices[i].is_MatrixExpr:
                        matrices[i] = matrices[i].__mul__(cls._from_args(nonmatrices))
                        nonmatrices = []
                        break
            else:
                return cls._from_args(nonmatrices + [mat_class(*matrices).doit(deep=False)])
        if mat_class == MatAdd:
            return mat_class(*matrices).doit(deep=False)
        return mat_class(cls._from_args(nonmatrices), *matrices).doit(deep=False)
    return _postprocessor
#: sympy.matrices.expressions.slice
from sympy.matrices.expressions.slice import MatrixSlice
from sympy.core.containers import Tuple as Tuple
def normalize(i, parentsize):
    if isinstance(i, slice):
        i = (i.start, i.stop, i.step)
    if not isinstance(i, (tuple, list, Tuple)):
        if (i < 0) == True:
            i += parentsize
        i = (i, i + 1, 1)
    i = list(i)
    if len(i) == 2:
        i.append(1)
    start, stop, step = i
    start = start or 0
    if stop is None:
        stop = parentsize
    if (start < 0) == True:
        start += parentsize
    if (stop < 0) == True:
        stop += parentsize
    step = step or 1
    if ((stop - start) * step < 1) == True:
        raise IndexError()
    return (start, stop, step)
def slice_of_slice(s, t):
    start1, stop1, step1 = s
    start2, stop2, step2 = t
    start = start1 + start2 * step1
    step = step1 * step2
    stop = start1 + step1 * stop2
    if stop > stop1:
        raise IndexError()
    return (start, stop, step)
def mat_slice_of_slice(parent, rowslice, colslice):
    row = slice_of_slice(parent.rowslice, rowslice)
    col = slice_of_slice(parent.colslice, colslice)
    return MatrixSlice(parent.parent, row, col)
#: sympy.matrices.immutable
from sympy.matrices.immutable import ImmutableDenseMatrix
from sympy.core.sympify import _sympify as _sympify
def sympify_mpmath_matrix(arg):
    mat = [_sympify(x) for x in arg]
    return ImmutableDenseMatrix(arg.rows, arg.cols, mat)
#: sympy.matrices.matrixbase
from sympy.matrices.matrixbase import a2idx
def MatrixBase__key2bounds(self, keys):
    islice, jslice = [isinstance(k, slice) for k in keys]
    if islice:
        if not self.rows:
            rlo = rhi = 0
        else:
            rlo, rhi = keys[0].indices(self.rows)[:2]
    else:
        rlo = a2idx(keys[0], self.rows)
        rhi = rlo + 1
    if jslice:
        if not self.cols:
            clo = chi = 0
        else:
            clo, chi = keys[1].indices(self.cols)[:2]
    else:
        clo = a2idx(keys[1], self.cols)
        chi = clo + 1
    return (rlo, rhi, clo, chi)
#: sympy.matrices.utilities
from sympy.matrices.utilities import _dotprodsimp
from sympy.matrices.utilities import _dotprodsimp_state
from sympy.matrices.utilities import dotprodsimp
from _thread import _local as local
class DotProdSimpState(local):

    def __init__(self):
        self.state = None
def _get_intermediate_simp(deffunc=lambda x: x, offfunc=lambda x: x, onfunc=_dotprodsimp, dotprodsimp=None):
    if dotprodsimp is False or _dotprodsimp_state.state is False:
        return offfunc
    if dotprodsimp is True or _dotprodsimp_state.state is True:
        return onfunc
    return deffunc
def _get_intermediate_simp_bool(default=False, dotprodsimp=None):
    return _get_intermediate_simp(default, False, True, dotprodsimp)
#: sympy.multipledispatch.conflict
from sympy.multipledispatch.conflict import supercedes
def edge(a, b, tie_breaker=hash):
    if supercedes(a, b):
        if supercedes(b, a):
            return tie_breaker(a) > tie_breaker(b)
        else:
            return True
    return False
#: sympy.multipledispatch.core
import inspect as inspect
def ismethod(func):
    signature = inspect.signature(func)
    return signature.parameters.get('self', None) is not None
#: sympy.multipledispatch.dispatcher
import inspect as inspect
import itertools as itl
from sympy.multipledispatch.dispatcher import str_signature
from sympy.multipledispatch.conflict import super_signature as super_signature
def source(func):
    s = 'File: %s\n\n' % inspect.getsourcefile(func)
    s = s + inspect.getsource(func)
    return s
def warning_text(name, amb):
    text = '\nAmbiguities exist in dispatched function %s\n\n' % name
    text += 'The following signatures may result in ambiguous behavior:\n'
    for pair in amb:
        text += '\t' + ', '.join(('[' + str_signature(s) + ']' for s in pair)) + '\n'
    text += '\n\nConsider making the following additions:\n\n'
    text += '\n\n'.join(['@dispatch(' + str_signature(super_signature(s)) + ')\ndef %s(...)' % name for s in amb])
    return text
def Dispatcher__dispatch_iter(self, *types):
    n = len(types)
    for signature in self.ordering:
        if len(signature) == n and all(map(issubclass, types, signature)):
            result = self.funcs[signature]
            yield result
def Dispatcher__cls__get_func_annotations(cls, func):
    params = cls.get_func_params(func)
    if params:
        Parameter = inspect.Parameter
        params = (param for param in params if param.kind in (Parameter.POSITIONAL_ONLY, Parameter.POSITIONAL_OR_KEYWORD))
        annotations = tuple((param.annotation for param in params))
        if not any((ann is Parameter.empty for ann in annotations)):
            return annotations
def Dispatcher__cls__get_func_params(cls, func):
    if hasattr(inspect, 'signature'):
        sig = inspect.signature(func)
        return sig.parameters.values()
def Dispatcher__help(self, *args, **kwargs):
    print(self._help(*args))
def MethodDispatcher__cls__get_func_params(cls, func):
    if hasattr(inspect, 'signature'):
        sig = inspect.signature(func)
        return itl.islice(sig.parameters.values(), 1, None)
#: sympy.ntheory.factor_
from collections.abc import MutableMapping as MutableMapping
from collections import OrderedDict as OrderedDict
from sympy.ntheory.factor_ import bisect_left
from sympy.ntheory.primetest import isprime as isprime
from sympy.external.ntheory import remove as remove
from sympy.ntheory.factor_ import sieve
class FactorCache(MutableMapping):

    def __init__(self, maxsize=None):
        self._cache = OrderedDict()
        self.maxsize = maxsize

    def __len__(self):
        return len(self._cache)

    def __contains__(self, n):
        return n in self._cache

    def __getitem__(self, n):
        factor = self.get(n)
        if factor is None:
            raise KeyError(f'{n} does not exist.')
        return factor

    def __setitem__(self, n, factor):
        if not (1 < factor <= n and n % factor == 0 and isprime(factor)):
            raise ValueError(f'{factor} is not a prime factor of {n}')
        self._cache[n] = max(self._cache.get(n, 0), factor)
        if self.maxsize is not None and len(self._cache) > self.maxsize:
            self._cache.popitem(False)

    def __delitem__(self, n):
        if n not in self._cache:
            raise KeyError(f'{n} does not exist.')
        del self._cache[n]

    def __iter__(self):
        return self._cache.__iter__()

    def cache_clear(self):
        self._cache = OrderedDict()

    @property
    def maxsize(self):
        return self._maxsize

    @maxsize.setter
    def maxsize(self, value):
        if value is not None and value <= 0:
            raise ValueError('maxsize must be None or a non-negative integer.')
        self._maxsize = value
        if value is not None:
            while len(self._cache) > value:
                self._cache.popitem(False)

    def get(self, n, default=None):
        if n <= sieve._list[-1]:
            if sieve._list[bisect_left(sieve._list, n)] == n:
                return n
        if n in self._cache:
            self._cache.move_to_end(n)
            return self._cache[n]
        if (factors := self.get_external(n)):
            self.add(n, factors)
            return self._cache[n]
        return default

    def add(self, n, factors):
        for p in sorted(factors, reverse=True):
            self[n] = p
            n, _ = remove(n, p)

    def FactorCache__get_external(self, n):
        return None
def FactorCache__get_external(self, n):
    return None
#: sympy.parsing.c.c_parser
class CCodeConverter:

    def __init__(self, *args, **kwargs):
        raise ImportError('Module not Installed')
#: sympy.parsing.fortran.fortran_parser
class ASR2PyVisitor:

    def __init__(self, *args, **kwargs):
        raise ImportError('lfortran not available')
#: sympy.parsing.sympy_parser
class ParenthesisGroup(list):
    pass
class AppliedFunction:

    def __init__(self, function, args, exponent=None):
        if exponent is None:
            exponent = []
        self.function = function
        self.args = args
        self.exponent = exponent
        self.items = ['function', 'args', 'exponent']

    def expand(self):
        return [self.function, *self.args]

    def __getitem__(self, index):
        return getattr(self, self.items[index])

    def __repr__(self):
        return 'AppliedFunction(%s, %s, %s)' % (self.function, self.args, self.exponent)
#: sympy.physics.biomechanics.activation
def ActivationBase__F(self):
    pass
def ActivationBase__M(self):
    pass
def ActivationBase__constants(self):
    pass
def ActivationBase__input_vars(self):
    pass
def ActivationBase__order(self):
    pass
def ActivationBase__p(self):
    pass
def ActivationBase__r(self):
    pass
def ActivationBase__rhs(self):
    pass
def ActivationBase__state_vars(self):
    pass
def ActivationBase__x(self):
    pass
#: sympy.physics.quantum.density#packages
from sympy.physics.quantum.density import Density
from sympy.matrices.dense import MutableDenseMatrix as Matrix
from sympy.core.function import expand as expand
from sympy.functions.elementary.exponential import log as log
from sympy.physics.quantum.matrixutils import numpy_ndarray as numpy_ndarray
from sympy.physics.quantum.represent import represent as represent
from sympy.physics.quantum.matrixutils import scipy_sparse_matrix as scipy_sparse_matrix
from sympy.physics.quantum.matrixutils import to_numpy as to_numpy
def entropy(density):
    if isinstance(density, Density):
        density = represent(density)
    if isinstance(density, scipy_sparse_matrix):
        density = to_numpy(density)
    if isinstance(density, Matrix):
        eigvals = density.eigenvals().keys()
        return expand(-sum((e * log(e) for e in eigvals)))
    elif isinstance(density, numpy_ndarray):
        import numpy as np
        eigvals = np.linalg.eigvals(density)
        return -np.sum(eigvals * np.log(eigvals))
    else:
        raise ValueError('numpy.ndarray, scipy.sparse or SymPy matrix expected')
#: sympy.physics.quantum.identitysearch
from sympy.physics.quantum.identitysearch import is_scalar_matrix
from sympy.physics.quantum.identitysearch import randint
def random_identity_search(gate_list, numgates, nqubits):
    gate_size = len(gate_list)
    circuit = ()
    for i in range(numgates):
        next_gate = gate_list[randint(0, gate_size - 1)]
        circuit = circuit + (next_gate,)
    is_scalar = is_scalar_matrix(circuit, nqubits, False)
    return circuit if is_scalar else None
#: sympy.physics.quantum.identitysearch#packages
from sympy.core.mul import Mul as Mul
from sympy.physics.quantum.represent import represent as represent
from sympy.external import import_module
np = import_module('numpy')
scipy = import_module('scipy', import_kwargs={'fromlist': ['sparse']})
def is_scalar_sparse_matrix(circuit, nqubits, identity_only, eps=1e-11):
    if not np or not scipy:
        pass
    matrix = represent(Mul(*circuit), nqubits=nqubits, format='scipy.sparse')
    if isinstance(matrix, int):
        return matrix == 1 if identity_only else True
    else:
        dense_matrix = matrix.todense().getA()
        bool_real = np.logical_and(dense_matrix.real > -eps, dense_matrix.real < eps)
        bool_imag = np.logical_and(dense_matrix.imag > -eps, dense_matrix.imag < eps)
        corrected_real = np.where(bool_real, 0.0, dense_matrix.real)
        corrected_imag = np.where(bool_imag, 0.0, dense_matrix.imag)
        corrected_imag = corrected_imag * complex(1j)
        corrected_dense = corrected_real + corrected_imag
        row_indices = corrected_dense.nonzero()[0]
        col_indices = corrected_dense.nonzero()[1]
        bool_indices = row_indices == col_indices
        is_diagonal = bool_indices.all()
        first_element = corrected_dense[0][0]
        if first_element == 0.0 + 0j:
            return False
        trace_of_corrected = (corrected_dense / first_element).trace()
        expected_trace = pow(2, nqubits)
        has_correct_trace = trace_of_corrected == expected_trace
        real_is_one = abs(first_element.real - 1.0) < eps
        imag_is_zero = abs(first_element.imag) < eps
        is_one = real_is_one and imag_is_zero
        is_identity = is_one if identity_only else True
        return bool(is_diagonal and has_correct_trace and is_identity)
#: sympy.physics.quantum.matrixutils
from sympy.core.expr import Expr as Expr
from sympy.physics.quantum.matrixutils import I
from sympy.matrices.matrixbase import MatrixBase as MatrixBase
from sympy.physics.quantum.matrixutils import numpy_ndarray
from sympy.physics.quantum.matrixutils import scipy_sparse_matrix
from sympy.external import import_module
np = import_module('numpy')
scipy = import_module('scipy', import_kwargs={'fromlist': ['sparse']})
sparse = scipy.sparse if scipy else None
def sympy_to_numpy(m, **options):
    if not np:
        raise ImportError
    dtype = options.get('dtype', 'complex')
    if isinstance(m, MatrixBase):
        return np.array(m.tolist(), dtype=dtype)
    elif isinstance(m, Expr):
        if m.is_Number or m.is_NumberSymbol or m == I:
            return complex(m)
    raise TypeError('Expected MatrixBase or complex scalar, got: %r' % m)
def sympy_to_scipy_sparse(m, **options):
    if not np or not sparse:
        raise ImportError
    dtype = options.get('dtype', 'complex')
    if isinstance(m, MatrixBase):
        return sparse.csr_matrix(np.array(m.tolist(), dtype=dtype))
    elif isinstance(m, Expr):
        if m.is_Number or m.is_NumberSymbol or m == I:
            return complex(m)
    raise TypeError('Expected MatrixBase or complex scalar, got: %r' % m)
def scipy_sparse_to_sympy(m, **options):
    return MatrixBase(m.todense())
def numpy_to_sympy(m, **options):
    return MatrixBase(m)
def to_numpy(m, **options):
    dtype = options.get('dtype', 'complex')
    if isinstance(m, (MatrixBase, Expr)):
        return sympy_to_numpy(m, dtype=dtype)
    elif isinstance(m, numpy_ndarray):
        return m
    elif isinstance(m, scipy_sparse_matrix):
        return m.todense()
    raise TypeError('Expected sympy/numpy/scipy.sparse matrix, got: %r' % m)
def to_scipy_sparse(m, **options):
    dtype = options.get('dtype', 'complex')
    if isinstance(m, (MatrixBase, Expr)):
        return sympy_to_scipy_sparse(m, dtype=dtype)
    elif isinstance(m, numpy_ndarray):
        if not sparse:
            raise ImportError
        return sparse.csr_matrix(m)
    elif isinstance(m, scipy_sparse_matrix):
        return m
    raise TypeError('Expected sympy/numpy/scipy.sparse matrix, got: %r' % m)
#: sympy.physics.quantum.matrixutils#packages
from sympy.core.expr import Expr as Expr
from sympy.matrices.matrixbase import MatrixBase as MatrixBase
from sympy.physics.quantum.matrixutils import S
from sympy.physics.quantum.matrixutils import _sympy_tensor_product
from sympy.matrices.dense import eye as eye
from sympy.physics.quantum.matrixutils import numpy_ndarray
from sympy.physics.quantum.matrixutils import numpy_to_sympy
from sympy.physics.quantum.matrixutils import scipy_sparse_matrix
from sympy.physics.quantum.matrixutils import scipy_sparse_to_sympy
from sympy.matrices.dense import zeros as zeros
from sympy.external import import_module
np = import_module('numpy')
scipy = import_module('scipy', import_kwargs={'fromlist': ['sparse']})
sparse = scipy.sparse if scipy else None
def to_sympy(m, **options):
    if isinstance(m, MatrixBase):
        return m
    elif isinstance(m, numpy_ndarray):
        return numpy_to_sympy(m)
    elif isinstance(m, scipy_sparse_matrix):
        return scipy_sparse_to_sympy(m)
    elif isinstance(m, Expr):
        return m
    raise TypeError('Expected sympy/numpy/scipy.sparse matrix, got: %r' % m)
def flatten_scalar(e):
    if isinstance(e, MatrixBase):
        if e.shape == (1, 1):
            e = e[0]
    if isinstance(e, (numpy_ndarray, scipy_sparse_matrix)):
        if e.shape == (1, 1):
            e = complex(e[0, 0])
    return e
def matrix_dagger(e):
    if isinstance(e, MatrixBase):
        return e.H
    elif isinstance(e, (numpy_ndarray, scipy_sparse_matrix)):
        return e.conjugate().transpose()
    raise TypeError('Expected sympy/numpy/scipy.sparse matrix, got: %r' % e)
def _numpy_tensor_product(*product):
    if not np:
        raise ImportError
    answer = product[0]
    for item in product[1:]:
        answer = np.kron(answer, item)
    return answer
def _scipy_sparse_tensor_product(*product):
    if not sparse:
        raise ImportError
    answer = product[0]
    for item in product[1:]:
        answer = sparse.kron(answer, item)
    return sparse.csr_matrix(answer)
def matrix_tensor_product(*product):
    if isinstance(product[0], MatrixBase):
        return _sympy_tensor_product(*product)
    elif isinstance(product[0], numpy_ndarray):
        return _numpy_tensor_product(*product)
    elif isinstance(product[0], scipy_sparse_matrix):
        return _scipy_sparse_tensor_product(*product)
def _numpy_eye(n):
    if not np:
        raise ImportError
    return np.array(np.eye(n, dtype='complex'))
def _scipy_sparse_eye(n):
    if not sparse:
        raise ImportError
    return sparse.eye(n, n, dtype='complex')
def matrix_eye(n, **options):
    format = options.get('format', 'sympy')
    if format == 'sympy':
        return eye(n)
    elif format == 'numpy':
        return _numpy_eye(n)
    elif format == 'scipy.sparse':
        return _scipy_sparse_eye(n)
    raise NotImplementedError('Invalid format: %r' % format)
def _numpy_zeros(m, n, **options):
    dtype = options.get('dtype', 'float64')
    if not np:
        raise ImportError
    return np.zeros((m, n), dtype=dtype)
def _scipy_sparse_zeros(m, n, **options):
    spmatrix = options.get('spmatrix', 'csr')
    dtype = options.get('dtype', 'float64')
    if not sparse:
        raise ImportError
    if spmatrix == 'lil':
        return sparse.lil_matrix((m, n), dtype=dtype)
    elif spmatrix == 'csr':
        return sparse.csr_matrix((m, n), dtype=dtype)
def matrix_zeros(m, n, **options):
    format = options.get('format', 'sympy')
    if format == 'sympy':
        return zeros(m, n)
    elif format == 'numpy':
        return _numpy_zeros(m, n, **options)
    elif format == 'scipy.sparse':
        return _scipy_sparse_zeros(m, n, **options)
    raise NotImplementedError('Invaild format: %r' % format)
def _numpy_matrix_to_zero(e):
    if not np:
        raise ImportError
    test = np.zeros_like(e)
    if np.allclose(e, test):
        return 0.0
    else:
        return e
def _scipy_sparse_matrix_to_zero(e):
    if not np:
        raise ImportError
    edense = e.todense()
    test = np.zeros_like(edense)
    if np.allclose(edense, test):
        return 0.0
    else:
        return e
def matrix_to_zero(e):
    if isinstance(e, MatrixBase):
        if zeros(*e.shape) == e:
            e = S.Zero
    elif isinstance(e, numpy_ndarray):
        e = _numpy_matrix_to_zero(e)
    elif isinstance(e, scipy_sparse_matrix):
        e = _scipy_sparse_matrix_to_zero(e)
    return e
#: sympy.physics.quantum.qasm
from sympy.physics.quantum.qasm import Qasm
def read_qasm_file(filename):
    return Qasm(*open(filename).readlines())
#: sympy.physics.quantum.represent#packages
from sympy.core.add import Add as Add
from sympy.physics.quantum.anticommutator import AntiCommutator as AntiCommutator
from sympy.physics.quantum.state import BraBase as BraBase
from sympy.physics.quantum.commutator import Commutator as Commutator
from sympy.physics.quantum.dagger import Dagger as Dagger
from sympy.core.expr import Expr as Expr
from sympy.physics.quantum.represent import I
from sympy.physics.quantum.innerproduct import InnerProduct as InnerProduct
from sympy.physics.quantum.state import KetBase as KetBase
from sympy.core.mul import Mul as Mul
from sympy.physics.quantum.operator import Operator as Operator
from sympy.physics.quantum.operator import OuterProduct as OuterProduct
from sympy.core.power import Pow as Pow
from sympy.physics.quantum.qexpr import QExpr as QExpr
from sympy.physics.quantum.tensorproduct import TensorProduct as TensorProduct
from sympy.physics.quantum.matrixutils import flatten_scalar as flatten_scalar
from sympy.physics.quantum.represent import get_basis
from sympy.physics.quantum.represent import integrate_result
from sympy.physics.quantum.represent import rep_expectation
from sympy.physics.quantum.represent import rep_innerproduct
def _sympy_to_scalar(e):
    if isinstance(e, Expr):
        if e.is_Integer:
            return int(e)
        elif e.is_Float:
            return float(e)
        elif e.is_Rational:
            return float(e)
        elif e.is_Number or e.is_NumberSymbol or e == I:
            return complex(e)
    raise TypeError('Expected number, got: %r' % e)
def represent(expr, **options):
    format = options.get('format', 'sympy')
    if format == 'numpy':
        import numpy as np
    if isinstance(expr, QExpr) and (not isinstance(expr, OuterProduct)):
        options['replace_none'] = False
        temp_basis = get_basis(expr, **options)
        if temp_basis is not None:
            options['basis'] = temp_basis
        try:
            return expr._represent(**options)
        except NotImplementedError as strerr:
            options['replace_none'] = True
            if isinstance(expr, (KetBase, BraBase)):
                try:
                    return rep_innerproduct(expr, **options)
                except NotImplementedError:
                    raise NotImplementedError(strerr)
            elif isinstance(expr, Operator):
                try:
                    return rep_expectation(expr, **options)
                except NotImplementedError:
                    raise NotImplementedError(strerr)
            else:
                raise NotImplementedError(strerr)
    elif isinstance(expr, Add):
        result = represent(expr.args[0], **options)
        for args in expr.args[1:]:
            result = result + represent(args, **options)
        return result
    elif isinstance(expr, Pow):
        base, exp = expr.as_base_exp()
        if format in ('numpy', 'scipy.sparse'):
            exp = _sympy_to_scalar(exp)
        base = represent(base, **options)
        if format == 'scipy.sparse' and exp < 0:
            from scipy.sparse.linalg import inv
            exp = -exp
            base = inv(base.tocsc()).tocsr()
        if format == 'numpy':
            return np.linalg.matrix_power(base, exp)
        return base ** exp
    elif isinstance(expr, TensorProduct):
        new_args = [represent(arg, **options) for arg in expr.args]
        return TensorProduct(*new_args)
    elif isinstance(expr, Dagger):
        return Dagger(represent(expr.args[0], **options))
    elif isinstance(expr, Commutator):
        A = expr.args[0]
        B = expr.args[1]
        return represent(Mul(A, B) - Mul(B, A), **options)
    elif isinstance(expr, AntiCommutator):
        A = expr.args[0]
        B = expr.args[1]
        return represent(Mul(A, B) + Mul(B, A), **options)
    elif not isinstance(expr, (Mul, OuterProduct, InnerProduct)):
        if format in ('numpy', 'scipy.sparse'):
            return _sympy_to_scalar(expr)
        return expr
    if not isinstance(expr, (Mul, OuterProduct, InnerProduct)):
        raise TypeError('Mul expected, got: %r' % expr)
    if 'index' in options:
        options['index'] += 1
    else:
        options['index'] = 1
    if 'unities' not in options:
        options['unities'] = []
    result = represent(expr.args[-1], **options)
    last_arg = expr.args[-1]
    for arg in reversed(expr.args[:-1]):
        if isinstance(last_arg, Operator):
            options['index'] += 1
            options['unities'].append(options['index'])
        elif isinstance(last_arg, BraBase) and isinstance(arg, KetBase):
            options['index'] += 1
        elif isinstance(last_arg, KetBase) and isinstance(arg, Operator):
            options['unities'].append(options['index'])
        elif isinstance(last_arg, KetBase) and isinstance(arg, BraBase):
            options['unities'].append(options['index'])
        next_arg = represent(arg, **options)
        if format == 'numpy' and isinstance(next_arg, np.ndarray):
            result = np.matmul(next_arg, result)
        else:
            result = next_arg * result
        last_arg = arg
    result = flatten_scalar(result)
    result = integrate_result(expr, result, **options)
    return result
#: sympy.physics.quantum.shor
from sympy.physics.quantum.shor import CMod
from sympy.core.mul import Mul as Mul
from sympy.physics.quantum.shor import OrderFindingException
from sympy.physics.quantum.qft import QFT as QFT
from sympy.physics.quantum.qubit import Qubit as Qubit
from sympy.physics.quantum.shor import getr
from sympy.physics.quantum.shor import igcd
from sympy.functions.elementary.exponential import log as log
import math as math
from sympy.physics.quantum.qubit import measure_partial_oneshot as measure_partial_oneshot
from sympy.physics.quantum.qapply import qapply as qapply
import random as random
from sympy.functions.elementary.miscellaneous import sqrt as sqrt
from sympy.utilities.iterables import variations as variations
def shor(N):
    a = random.randrange(N - 2) + 2
    if igcd(N, a) != 1:
        return igcd(N, a)
    r = period_find(a, N)
    if r % 2 == 1:
        shor(N)
    answer = (igcd(a ** (r / 2) - 1, N), igcd(a ** (r / 2) + 1, N))
    return answer
def period_find(a, N):
    epsilon = 0.5
    t = int(2 * math.ceil(log(N, 2)))
    start = [0 for x in range(t)]
    factor = 1 / sqrt(2 ** t)
    qubits = 0
    for arr in variations(range(2), t, repetition=True):
        qbitArray = list(arr) + start
        qubits = qubits + Qubit(*qbitArray)
    circuit = (factor * qubits).expand()
    circuit = CMod(t, a, N) * circuit
    circuit = qapply(circuit)
    for i in range(t):
        circuit = measure_partial_oneshot(circuit, i)
    circuit = qapply(QFT(t, t * 2).decompose() * circuit, floatingPoint=True)
    for i in range(t):
        circuit = measure_partial_oneshot(circuit, i + t)
    if isinstance(circuit, Qubit):
        register = circuit
    elif isinstance(circuit, Mul):
        register = circuit.args[-1]
    else:
        register = circuit.args[-1].args[-1]
    n = 1
    answer = 0
    for i in range(len(register) / 2):
        answer += n * register[i + t]
        n = n << 1
    if answer == 0:
        raise OrderFindingException('Order finder returned 0. Happens with chance %f' % epsilon)
    g = getr(answer, 2 ** t, N)
    return g
#: sympy.physics.secondquant
from sympy.printing.str import StrPrinter as StrPrinter
class KeyPrinter(StrPrinter):

    def _print_Dummy(self, expr):
        return '(%s_%i)' % (expr.name, expr.dummy_index)
#: sympy.plotting.plot#rest
from sympy.core.symbol import Dummy as Dummy
from sympy.core.expr import Expr as Expr
from sympy.core.containers import Tuple as Tuple
def check_arguments(args, expr_len, nb_of_free_symbols):
    if not args:
        return []
    if expr_len > 1 and isinstance(args[0], Expr):
        if len(args) < expr_len:
            raise ValueError('len(args) should not be less than expr_len')
        for i in range(len(args)):
            if isinstance(args[i], Tuple):
                break
        else:
            i = len(args) + 1
        exprs = Tuple(*args[:i])
        free_symbols = list(set().union(*[e.free_symbols for e in exprs]))
        if len(args) == expr_len + nb_of_free_symbols:
            plots = [exprs + Tuple(*args[expr_len:])]
        else:
            default_range = Tuple(-10, 10)
            ranges = []
            for symbol in free_symbols:
                ranges.append(Tuple(symbol) + default_range)
            for i in range(len(free_symbols) - nb_of_free_symbols):
                ranges.append(Tuple(Dummy()) + default_range)
            plots = [exprs + Tuple(*ranges)]
        return plots
    if isinstance(args[0], Expr) or (isinstance(args[0], Tuple) and len(args[0]) == expr_len and (expr_len != 3)):
        for i in range(len(args)):
            if isinstance(args[i], Tuple) and len(args[i]) != expr_len:
                break
            if not isinstance(args[i], Tuple):
                args[i] = Tuple(args[i])
        else:
            i = len(args) + 1
        exprs = args[:i]
        assert all((isinstance(e, Expr) for expr in exprs for e in expr))
        free_symbols = list(set().union(*[e.free_symbols for expr in exprs for e in expr]))
        if len(free_symbols) > nb_of_free_symbols:
            raise ValueError('The number of free_symbols in the expression is greater than %d' % nb_of_free_symbols)
        if len(args) == i + nb_of_free_symbols and isinstance(args[i], Tuple):
            ranges = Tuple(*list(args[i:i + nb_of_free_symbols]))
            plots = [expr + ranges for expr in exprs]
            return plots
        else:
            default_range = Tuple(-10, 10)
            ranges = []
            for symbol in free_symbols:
                ranges.append(Tuple(symbol) + default_range)
            for i in range(nb_of_free_symbols - len(free_symbols)):
                ranges.append(Tuple(Dummy()) + default_range)
            ranges = Tuple(*ranges)
            plots = [expr + ranges for expr in exprs]
            return plots
    elif isinstance(args[0], Tuple) and len(args[0]) == expr_len + nb_of_free_symbols:
        for arg in args:
            for i in range(expr_len):
                if not isinstance(arg[i], Expr):
                    raise ValueError('Expected an expression, given %s' % str(arg[i]))
            for i in range(nb_of_free_symbols):
                if not len(arg[i + expr_len]) == 3:
                    raise ValueError('The ranges should be a tuple of length 3, got %s' % str(arg[i + expr_len]))
        return args
#: sympy.plotting.series
from collections.abc import Callable as Callable
from sympy.core.expr import Expr as Expr
from sympy.printing.pycode import PythonCodePrinter as PythonCodePrinter
from sympy.plotting.series import SurfaceOver2DRangeSeries
from sympy.core.function import arity as arity
from sympy.plotting.series import centers_of_faces
from sympy.plotting.series import centers_of_segments
from sympy.core.sorting import default_sort_key as default_sort_key
from sympy.external.importtools import import_module as import_module
from sympy.plotting.intervalmath.interval_arithmetic import interval as interval
from sympy.utilities.lambdify import lambdify as lambdify
from sympy.printing.precedence import precedence as precedence
from sympy.utilities.exceptions import sympy_deprecation_warning as sympy_deprecation_warning
import warnings as warnings
class IntervalMathPrinter(PythonCodePrinter):

    def _print_And(self, expr):
        PREC = precedence(expr)
        return ' & '.join((self.parenthesize(a, PREC) for a in sorted(expr.args, key=default_sort_key)))

    def _print_Or(self, expr):
        PREC = precedence(expr)
        return ' | '.join((self.parenthesize(a, PREC) for a in sorted(expr.args, key=default_sort_key)))
def _adaptive_eval(f, x):
    np = import_module('numpy')
    y = f(x)
    if isinstance(y, Expr) and (not y.is_Number):
        y = y.evalf()
    y = complex(y)
    if y.imag > 1e-08:
        return np.nan
    return y.real
def flat(x, y, z, eps=0.001):
    np = import_module('numpy')
    vector_a = (x - y).astype(float)
    vector_b = (z - y).astype(float)
    dot_product = np.dot(vector_a, vector_b)
    vector_a_norm = np.linalg.norm(vector_a)
    vector_b_norm = np.linalg.norm(vector_b)
    cos_theta = dot_product / (vector_a_norm * vector_b_norm)
    return abs(cos_theta + 1) < eps
def LineOver1DRangeSeries___adaptive_sampling_helper(self, f):
    np = import_module('numpy')
    x_coords = []
    y_coords = []

    def sample(p, q, depth):
        random = 0.45 + np.random.rand() * 0.1
        if self.xscale == 'log':
            xnew = 10 ** (np.log10(p[0]) + random * (np.log10(q[0]) - np.log10(p[0])))
        else:
            xnew = p[0] + random * (q[0] - p[0])
        ynew = _adaptive_eval(f, xnew)
        new_point = np.array([xnew, ynew])
        if depth > self.depth:
            x_coords.append(q[0])
            y_coords.append(q[1])
        elif depth < 6:
            sample(p, new_point, depth + 1)
            sample(new_point, q, depth + 1)
        elif p[1] is None and q[1] is None:
            if self.xscale == 'log':
                xarray = np.logspace(p[0], q[0], 10)
            else:
                xarray = np.linspace(p[0], q[0], 10)
            yarray = list(map(f, xarray))
            if not all((y is None for y in yarray)):
                for i in range(len(yarray) - 1):
                    if not (yarray[i] is None and yarray[i + 1] is None):
                        sample([xarray[i], yarray[i]], [xarray[i + 1], yarray[i + 1]], depth + 1)
        elif p[1] is None or q[1] is None or new_point[1] is None or (not flat(p, new_point, q)):
            sample(p, new_point, depth + 1)
            sample(new_point, q, depth + 1)
        else:
            x_coords.append(q[0])
            y_coords.append(q[1])
    f_start = _adaptive_eval(f, self.start.real)
    f_end = _adaptive_eval(f, self.end.real)
    x_coords.append(self.start.real)
    y_coords.append(f_start)
    sample(np.array([self.start.real, f_start]), np.array([self.end.real, f_end]), 0)
    return (x_coords, y_coords)
def Parametric2DLineSeries___adaptive_sampling_helper(self, f_x, f_y):
    x_coords = []
    y_coords = []
    param = []

    def sample(param_p, param_q, p, q, depth):
        np = import_module('numpy')
        random = 0.45 + np.random.rand() * 0.1
        param_new = param_p + random * (param_q - param_p)
        xnew = _adaptive_eval(f_x, param_new)
        ynew = _adaptive_eval(f_y, param_new)
        new_point = np.array([xnew, ynew])
        if depth > self.depth:
            x_coords.append(q[0])
            y_coords.append(q[1])
            param.append(param_p)
        elif depth < 6:
            sample(param_p, param_new, p, new_point, depth + 1)
            sample(param_new, param_q, new_point, q, depth + 1)
        elif p[0] is None and q[1] is None or (p[1] is None and q[1] is None):
            param_array = np.linspace(param_p, param_q, 10)
            x_array = [_adaptive_eval(f_x, t) for t in param_array]
            y_array = [_adaptive_eval(f_y, t) for t in param_array]
            if not all((x is None and y is None for x, y in zip(x_array, y_array))):
                for i in range(len(y_array) - 1):
                    if x_array[i] is not None and y_array[i] is not None or (x_array[i + 1] is not None and y_array[i + 1] is not None):
                        point_a = [x_array[i], y_array[i]]
                        point_b = [x_array[i + 1], y_array[i + 1]]
                        sample(param_array[i], param_array[i], point_a, point_b, depth + 1)
        elif p[0] is None or p[1] is None or q[1] is None or (q[0] is None) or (not flat(p, new_point, q)):
            sample(param_p, param_new, p, new_point, depth + 1)
            sample(param_new, param_q, new_point, q, depth + 1)
        else:
            x_coords.append(q[0])
            y_coords.append(q[1])
            param.append(param_p)
    f_start_x = _adaptive_eval(f_x, self.start)
    f_start_y = _adaptive_eval(f_y, self.start)
    start = [f_start_x, f_start_y]
    f_end_x = _adaptive_eval(f_x, self.end)
    f_end_y = _adaptive_eval(f_y, self.end)
    end = [f_end_x, f_end_y]
    x_coords.append(f_start_x)
    y_coords.append(f_start_y)
    param.append(self.start)
    sample(self.start, self.end, start, end, 0)
    return (x_coords, y_coords, param)
def ImplicitSeries___adaptive_eval(self):
    import sympy.plotting.intervalmath.lib_interval as li
    user_functions = {}
    printer = IntervalMathPrinter({'fully_qualified_modules': False, 'inline': True, 'allow_unknown_functions': True, 'user_functions': user_functions})
    keys = [t for t in dir(li) if '__' not in t and t not in ['import_module', 'interval']]
    vals = [getattr(li, k) for k in keys]
    d = dict(zip(keys, vals))
    func = lambdify((self.var_x, self.var_y), self.expr, modules=[d], printer=printer)
    data = None
    try:
        data = self._get_raster_interval(func)
    except NameError as err:
        warnings.warn('Adaptive meshing could not be applied to the expression, as some functions are not yet implemented in the interval math module:\n\nNameError: %s\n\n' % err + 'Proceeding with uniform meshing.')
        self.adaptive = False
    except TypeError:
        warnings.warn('Adaptive meshing could not be applied to the expression. Using uniform meshing.')
        self.adaptive = False
    return data
def ImplicitSeries___get_raster_interval(self, func):
    np = import_module('numpy')
    k = self.depth
    interval_list = []
    sx, sy = [float(t) for t in [self.start_x, self.start_y]]
    ex, ey = [float(t) for t in [self.end_x, self.end_y]]
    xsample = np.linspace(sx, ex, 33)
    ysample = np.linspace(sy, ey, 33)
    jitterx = (np.random.rand(len(xsample)) * 2 - 1) * (ex - sx) / 2 ** 20
    jittery = (np.random.rand(len(ysample)) * 2 - 1) * (ey - sy) / 2 ** 20
    xsample += jitterx
    ysample += jittery
    xinter = [interval(x1, x2) for x1, x2 in zip(xsample[:-1], xsample[1:])]
    yinter = [interval(y1, y2) for y1, y2 in zip(ysample[:-1], ysample[1:])]
    interval_list = [[x, y] for x in xinter for y in yinter]
    plot_list = []

    def refine_pixels(interval_list):
        temp_interval_list = []
        plot_list = []
        for intervals in interval_list:
            intervalx = intervals[0]
            intervaly = intervals[1]
            func_eval = func(intervalx, intervaly)
            if func_eval[1] is False or func_eval[0] is False:
                pass
            elif func_eval == (True, True):
                plot_list.append([intervalx, intervaly])
            elif func_eval[1] is None or func_eval[0] is None:
                avgx = intervalx.mid
                avgy = intervaly.mid
                a = interval(intervalx.start, avgx)
                b = interval(avgx, intervalx.end)
                c = interval(intervaly.start, avgy)
                d = interval(avgy, intervaly.end)
                temp_interval_list.append([a, c])
                temp_interval_list.append([a, d])
                temp_interval_list.append([b, c])
                temp_interval_list.append([b, d])
        return (temp_interval_list, plot_list)
    while k >= 0 and len(interval_list):
        interval_list, plot_list_temp = refine_pixels(interval_list)
        plot_list.extend(plot_list_temp)
        k = k - 1
    if self.has_equality:
        for intervals in interval_list:
            intervalx = intervals[0]
            intervaly = intervals[1]
            func_eval = func(intervalx, intervaly)
            if func_eval[1] and func_eval[0] is not False:
                plot_list.append([intervalx, intervaly])
    return (plot_list, 'fill')
def Line2DBaseSeries__get_segments(self):
    sympy_deprecation_warning('\n            The Line2DBaseSeries.get_segments() method is deprecated.\n\n            Instead, use the MatplotlibBackend.get_segments() method, or use\n            The get_points() or get_data() methods.\n            ', deprecated_since_version='1.9', active_deprecations_target='deprecated-get-segments')
    np = import_module('numpy')
    points = type(self).get_data(self)
    points = np.ma.array(points).T.reshape(-1, 1, self._dim)
    return np.ma.concatenate([points[:-1], points[1:]], axis=1)
def Line2DBaseSeries__get_color_array(self):
    np = import_module('numpy')
    c = self.line_color
    if hasattr(c, '__call__'):
        f = np.vectorize(c)
        nargs = arity(c)
        if nargs == 1 and self.is_parametric:
            x = self.get_parameter_points()
            return f(centers_of_segments(x))
        else:
            variables = list(map(centers_of_segments, self.get_points()))
            if nargs == 1:
                return f(variables[0])
            elif nargs == 2:
                return f(*variables[:2])
            else:
                return f(*variables)
    else:
        return c * np.ones(self.nb_of_points)
def SurfaceBaseSeries__get_color_array(self):
    np = import_module('numpy')
    c = self.surface_color
    if isinstance(c, Callable):
        f = np.vectorize(c)
        nargs = arity(c)
        if self.is_parametric:
            variables = list(map(centers_of_faces, self.get_parameter_meshes()))
            if nargs == 1:
                return f(variables[0])
            elif nargs == 2:
                return f(*variables)
        variables = list(map(centers_of_faces, self.get_meshes()))
        if nargs == 1:
            return f(variables[0])
        elif nargs == 2:
            return f(*variables[:2])
        else:
            return f(*variables)
    elif isinstance(self, SurfaceOver2DRangeSeries):
        return c * np.ones(min(self.nb_of_points_x, self.nb_of_points_y))
    else:
        return c * np.ones(min(self.nb_of_points_u, self.nb_of_points_v))
#: sympy.plotting.utils#rest
from sympy.logic.boolalg import BooleanFunction as BooleanFunction
from sympy.core.expr import Expr as Expr
from sympy.core.relational import Relational as Relational
from sympy.core.containers import Tuple as Tuple
from sympy.plotting.utils import _create_ranges
from sympy.plotting.utils import _is_range
from sympy.plotting.utils import _unpack_args
def _check_arguments(args, nexpr, npar, **kwargs):
    if not args:
        return []
    output = []
    params = kwargs.get('params', None)
    if all((isinstance(a, (Expr, Relational, BooleanFunction)) for a in args[:nexpr])):
        exprs, ranges, label, rendering_kw = _unpack_args(*args)
        free_symbols = set().union(*[e.free_symbols for e in exprs])
        ranges = _create_ranges(exprs, ranges, npar, label, params)
        if nexpr > 1:
            if len(exprs) == nexpr:
                exprs = (tuple(exprs),)
        for expr in exprs:
            is_expr = isinstance(expr, (Expr, Relational, BooleanFunction))
            e = (expr,) if is_expr else expr
            output.append((*e, *ranges, label, rendering_kw))
    else:
        _, ranges, labels, rendering_kw = _unpack_args(*args)
        labels = [labels] if labels else []
        n = len(ranges) + len(labels) + (len(rendering_kw) if rendering_kw is not None else 0)
        new_args = args[:-n] if n > 0 else args
        if not isinstance(new_args[0], (list, tuple, Tuple)):
            new_args = [new_args]
        for arg in new_args:
            l = [a for a in arg if isinstance(a, str)]
            if not l:
                l = labels
            r = [a for a in arg if _is_range(a)]
            if not r:
                r = ranges.copy()
            rend_kw = [a for a in arg if isinstance(a, dict)]
            rend_kw = rendering_kw if len(rend_kw) == 0 else rend_kw[0]
            arg = [arg[i] for i in range(nexpr)]
            free_symbols = set()
            if all((not callable(a) for a in arg)):
                free_symbols = free_symbols.union(*[a.free_symbols for a in arg])
            if len(r) != npar:
                r = _create_ranges(arg, r, npar, '', params)
            label = None if not l else l[0]
            output.append((*arg, *r, label, rend_kw))
    return output
#: sympy.polys.agca.ideals
def Ideal__reduce_element(self, x):
    return x
#: sympy.polys.agca.modules
from sympy.polys.polyerrors import CoercionFailed as CoercionFailed
def Module__convert(self, elem, M=None):
    if not isinstance(elem, self.dtype):
        raise CoercionFailed
    return elem
#: sympy.polys.compatibility
from sympy.polys.factortools import dmp_gf_factor as dmp_gf_factor
from sympy.polys.sqfreetools import dmp_gf_sqf_list as dmp_gf_sqf_list
from sympy.polys.sqfreetools import dmp_gf_sqf_part as dmp_gf_sqf_part
from sympy.polys.densebasic import dmp_to_dict as dmp_to_dict
from sympy.polys.factortools import dup_gf_factor as dup_gf_factor
from sympy.polys.sqfreetools import dup_gf_sqf_list as dup_gf_sqf_list
from sympy.polys.sqfreetools import dup_gf_sqf_part as dup_gf_sqf_part
from sympy.polys.euclidtools import dup_inner_gcd as dup_inner_gcd
from sympy.polys.rootisolation import dup_inner_isolate_negative_roots as dup_inner_isolate_negative_roots
from sympy.polys.rootisolation import dup_inner_isolate_positive_roots as dup_inner_isolate_positive_roots
from sympy.polys.rootisolation import dup_inner_isolate_real_roots as dup_inner_isolate_real_roots
from sympy.polys.rootisolation import dup_inner_refine_real_root as dup_inner_refine_real_root
from sympy.polys.euclidtools import dup_inner_subresultants as dup_inner_subresultants
from sympy.polys.rootisolation import dup_outer_refine_real_root as dup_outer_refine_real_root
from sympy.polys.rootisolation import dup_step_refine_real_root as dup_step_refine_real_root
from sympy.polys.factortools import dup_zz_zassenhaus as dup_zz_zassenhaus
from sympy.polys.galoistools import gf_LC as gf_LC
from sympy.polys.galoistools import gf_Qmatrix as gf_Qmatrix
from sympy.polys.galoistools import gf_TC as gf_TC
from sympy.polys.galoistools import gf_add as gf_add
from sympy.polys.galoistools import gf_add_ground as gf_add_ground
from sympy.polys.galoistools import gf_add_mul as gf_add_mul
from sympy.polys.galoistools import gf_berlekamp as gf_berlekamp
from sympy.polys.galoistools import gf_cofactors as gf_cofactors
from sympy.polys.galoistools import gf_compose as gf_compose
from sympy.polys.galoistools import gf_compose_mod as gf_compose_mod
from sympy.polys.galoistools import gf_ddf_shoup as gf_ddf_shoup
from sympy.polys.galoistools import gf_ddf_zassenhaus as gf_ddf_zassenhaus
from sympy.polys.galoistools import gf_degree as gf_degree
from sympy.polys.galoistools import gf_diff as gf_diff
from sympy.polys.galoistools import gf_div as gf_div
from sympy.polys.galoistools import gf_edf_shoup as gf_edf_shoup
from sympy.polys.galoistools import gf_edf_zassenhaus as gf_edf_zassenhaus
from sympy.polys.galoistools import gf_eval as gf_eval
from sympy.polys.galoistools import gf_expand as gf_expand
from sympy.polys.galoistools import gf_exquo as gf_exquo
from sympy.polys.galoistools import gf_factor as gf_factor
from sympy.polys.galoistools import gf_factor_sqf as gf_factor_sqf
from sympy.polys.galoistools import gf_from_dict as gf_from_dict
from sympy.polys.galoistools import gf_from_int_poly as gf_from_int_poly
from sympy.polys.galoistools import gf_gcd as gf_gcd
from sympy.polys.galoistools import gf_gcdex as gf_gcdex
from sympy.polys.galoistools import gf_irred_p_ben_or as gf_irred_p_ben_or
from sympy.polys.galoistools import gf_irred_p_rabin as gf_irred_p_rabin
from sympy.polys.galoistools import gf_irreducible as gf_irreducible
from sympy.polys.galoistools import gf_irreducible_p as gf_irreducible_p
from sympy.polys.galoistools import gf_lcm as gf_lcm
from sympy.polys.galoistools import gf_lshift as gf_lshift
from sympy.polys.galoistools import gf_monic as gf_monic
from sympy.polys.galoistools import gf_mul as gf_mul
from sympy.polys.galoistools import gf_mul_ground as gf_mul_ground
from sympy.polys.galoistools import gf_multi_eval as gf_multi_eval
from sympy.polys.galoistools import gf_neg as gf_neg
from sympy.polys.galoistools import gf_pow as gf_pow
from sympy.polys.galoistools import gf_pow_mod as gf_pow_mod
from sympy.polys.galoistools import gf_quo as gf_quo
from sympy.polys.galoistools import gf_quo_ground as gf_quo_ground
from sympy.polys.galoistools import gf_random as gf_random
from sympy.polys.galoistools import gf_rem as gf_rem
from sympy.polys.galoistools import gf_rshift as gf_rshift
from sympy.polys.galoistools import gf_shoup as gf_shoup
from sympy.polys.galoistools import gf_sqf_p as gf_sqf_p
from sympy.polys.galoistools import gf_sqf_part as gf_sqf_part
from sympy.polys.galoistools import gf_sqr as gf_sqr
from sympy.polys.galoistools import gf_strip as gf_strip
from sympy.polys.galoistools import gf_sub as gf_sub
from sympy.polys.galoistools import gf_sub_ground as gf_sub_ground
from sympy.polys.galoistools import gf_sub_mul as gf_sub_mul
from sympy.polys.galoistools import gf_to_dict as gf_to_dict
from sympy.polys.galoistools import gf_to_int_poly as gf_to_int_poly
from sympy.polys.galoistools import gf_trace_map as gf_trace_map
from sympy.polys.galoistools import gf_zassenhaus as gf_zassenhaus
class IPolys:

    def dup_inner_subresultants(self, f, g):
        prs, sres = dup_inner_subresultants(self.to_dense(f), self.to_dense(g), self.domain)
        return (list(map(self.from_dense, prs)), sres)

    def dup_inner_gcd(self, f, g):
        H, F, G = dup_inner_gcd(self.to_dense(f), self.to_dense(g), self.domain)
        return (self.from_dense(H), self.from_dense(F), self.from_dense(G))

    def dup_zz_zassenhaus(self, f):
        factors = dup_zz_zassenhaus(self.to_dense(f), self.domain)
        return [(self.from_dense(g), k) for g, k in factors]

    def dup_gf_factor(self, f):
        coeff, factors = dup_gf_factor(self.to_dense(f), self.domain)
        return (coeff, [(self.from_dense(g), k) for g, k in factors])

    def dmp_gf_factor(self, f):
        coeff, factors = dmp_gf_factor(self.to_dense(f), self.ngens - 1, self.domain)
        return (coeff, [(self.from_dense(g), k) for g, k in factors])

    def dup_gf_sqf_part(self, f):
        return self.from_dense(dup_gf_sqf_part(self.to_dense(f), self.domain))

    def dmp_gf_sqf_part(self, f):
        return self.from_dense(dmp_gf_sqf_part(self.to_dense(f), self.domain))

    def dup_gf_sqf_list(self, f, all=False):
        coeff, factors = dup_gf_sqf_list(self.to_dense(f), self.domain, all=all)
        return (coeff, [(self.from_dense(g), k) for g, k in factors])

    def dmp_gf_sqf_list(self, f, all=False):
        coeff, factors = dmp_gf_sqf_list(self.to_dense(f), self.ngens - 1, self.domain, all=all)
        return (coeff, [(self.from_dense(g), k) for g, k in factors])

    def dup_step_refine_real_root(self, f, M, fast=False):
        return dup_step_refine_real_root(self.to_dense(f), M, self.domain, fast=fast)

    def dup_inner_refine_real_root(self, f, M, eps=None, steps=None, disjoint=None, fast=False, mobius=False):
        return dup_inner_refine_real_root(self.to_dense(f), M, self.domain, eps=eps, steps=steps, disjoint=disjoint, fast=fast, mobius=mobius)

    def dup_outer_refine_real_root(self, f, s, t, eps=None, steps=None, disjoint=None, fast=False):
        return dup_outer_refine_real_root(self.to_dense(f), s, t, self.domain, eps=eps, steps=steps, disjoint=disjoint, fast=fast)

    def dup_inner_isolate_real_roots(self, f, eps=None, fast=False):
        return dup_inner_isolate_real_roots(self.to_dense(f), self.domain, eps=eps, fast=fast)

    def dup_inner_isolate_positive_roots(self, f, eps=None, inf=None, sup=None, fast=False, mobius=False):
        return dup_inner_isolate_positive_roots(self.to_dense(f), self.domain, eps=eps, inf=inf, sup=sup, fast=fast, mobius=mobius)

    def dup_inner_isolate_negative_roots(self, f, inf=None, sup=None, eps=None, fast=False, mobius=False):
        return dup_inner_isolate_negative_roots(self.to_dense(f), self.domain, inf=inf, sup=sup, eps=eps, fast=fast, mobius=mobius)

    def to_gf_dense(self, element):
        return gf_strip([self.domain.dom.convert(c, self.domain) for c in self.wrap(element).to_dense()])

    def from_gf_dense(self, element):
        return self.from_dict(dmp_to_dict(element, self.ngens - 1, self.domain.dom))

    def gf_degree(self, f):
        return gf_degree(self.to_gf_dense(f))

    def gf_LC(self, f):
        return gf_LC(self.to_gf_dense(f), self.domain.dom)

    def gf_TC(self, f):
        return gf_TC(self.to_gf_dense(f), self.domain.dom)

    def gf_strip(self, f):
        return self.from_gf_dense(gf_strip(self.to_gf_dense(f)))

    def gf_trunc(self, f):
        return self.from_gf_dense(gf_strip(self.to_gf_dense(f), self.domain.mod))

    def gf_normal(self, f):
        return self.from_gf_dense(gf_strip(self.to_gf_dense(f), self.domain.mod, self.domain.dom))

    def gf_from_dict(self, f):
        return self.from_gf_dense(gf_from_dict(f, self.domain.mod, self.domain.dom))

    def gf_to_dict(self, f, symmetric=True):
        return gf_to_dict(self.to_gf_dense(f), self.domain.mod, symmetric=symmetric)

    def gf_from_int_poly(self, f):
        return self.from_gf_dense(gf_from_int_poly(f, self.domain.mod))

    def gf_to_int_poly(self, f, symmetric=True):
        return gf_to_int_poly(self.to_gf_dense(f), self.domain.mod, symmetric=symmetric)

    def gf_neg(self, f):
        return self.from_gf_dense(gf_neg(self.to_gf_dense(f), self.domain.mod, self.domain.dom))

    def gf_add_ground(self, f, a):
        return self.from_gf_dense(gf_add_ground(self.to_gf_dense(f), a, self.domain.mod, self.domain.dom))

    def gf_sub_ground(self, f, a):
        return self.from_gf_dense(gf_sub_ground(self.to_gf_dense(f), a, self.domain.mod, self.domain.dom))

    def gf_mul_ground(self, f, a):
        return self.from_gf_dense(gf_mul_ground(self.to_gf_dense(f), a, self.domain.mod, self.domain.dom))

    def gf_quo_ground(self, f, a):
        return self.from_gf_dense(gf_quo_ground(self.to_gf_dense(f), a, self.domain.mod, self.domain.dom))

    def gf_add(self, f, g):
        return self.from_gf_dense(gf_add(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_sub(self, f, g):
        return self.from_gf_dense(gf_sub(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_mul(self, f, g):
        return self.from_gf_dense(gf_mul(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_sqr(self, f):
        return self.from_gf_dense(gf_sqr(self.to_gf_dense(f), self.domain.mod, self.domain.dom))

    def gf_add_mul(self, f, g, h):
        return self.from_gf_dense(gf_add_mul(self.to_gf_dense(f), self.to_gf_dense(g), self.to_gf_dense(h), self.domain.mod, self.domain.dom))

    def gf_sub_mul(self, f, g, h):
        return self.from_gf_dense(gf_sub_mul(self.to_gf_dense(f), self.to_gf_dense(g), self.to_gf_dense(h), self.domain.mod, self.domain.dom))

    def gf_expand(self, F):
        return self.from_gf_dense(gf_expand(list(map(self.to_gf_dense, F)), self.domain.mod, self.domain.dom))

    def gf_div(self, f, g):
        q, r = gf_div(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom)
        return (self.from_gf_dense(q), self.from_gf_dense(r))

    def gf_rem(self, f, g):
        return self.from_gf_dense(gf_rem(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_quo(self, f, g):
        return self.from_gf_dense(gf_quo(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_exquo(self, f, g):
        return self.from_gf_dense(gf_exquo(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_lshift(self, f, n):
        return self.from_gf_dense(gf_lshift(self.to_gf_dense(f), n, self.domain.dom))

    def gf_rshift(self, f, n):
        return self.from_gf_dense(gf_rshift(self.to_gf_dense(f), n, self.domain.dom))

    def gf_pow(self, f, n):
        return self.from_gf_dense(gf_pow(self.to_gf_dense(f), n, self.domain.mod, self.domain.dom))

    def gf_pow_mod(self, f, n, g):
        return self.from_gf_dense(gf_pow_mod(self.to_gf_dense(f), n, self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_cofactors(self, f, g):
        h, cff, cfg = gf_cofactors(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom)
        return (self.from_gf_dense(h), self.from_gf_dense(cff), self.from_gf_dense(cfg))

    def gf_gcd(self, f, g):
        return self.from_gf_dense(gf_gcd(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_lcm(self, f, g):
        return self.from_gf_dense(gf_lcm(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_gcdex(self, f, g):
        return self.from_gf_dense(gf_gcdex(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_monic(self, f):
        return self.from_gf_dense(gf_monic(self.to_gf_dense(f), self.domain.mod, self.domain.dom))

    def gf_diff(self, f):
        return self.from_gf_dense(gf_diff(self.to_gf_dense(f), self.domain.mod, self.domain.dom))

    def gf_eval(self, f, a):
        return gf_eval(self.to_gf_dense(f), a, self.domain.mod, self.domain.dom)

    def gf_multi_eval(self, f, A):
        return gf_multi_eval(self.to_gf_dense(f), A, self.domain.mod, self.domain.dom)

    def gf_compose(self, f, g):
        return self.from_gf_dense(gf_compose(self.to_gf_dense(f), self.to_gf_dense(g), self.domain.mod, self.domain.dom))

    def gf_compose_mod(self, g, h, f):
        return self.from_gf_dense(gf_compose_mod(self.to_gf_dense(g), self.to_gf_dense(h), self.to_gf_dense(f), self.domain.mod, self.domain.dom))

    def gf_trace_map(self, a, b, c, n, f):
        a = self.to_gf_dense(a)
        b = self.to_gf_dense(b)
        c = self.to_gf_dense(c)
        f = self.to_gf_dense(f)
        U, V = gf_trace_map(a, b, c, n, f, self.domain.mod, self.domain.dom)
        return (self.from_gf_dense(U), self.from_gf_dense(V))

    def gf_random(self, n):
        return self.from_gf_dense(gf_random(n, self.domain.mod, self.domain.dom))

    def gf_irreducible(self, n):
        return self.from_gf_dense(gf_irreducible(n, self.domain.mod, self.domain.dom))

    def gf_irred_p_ben_or(self, f):
        return gf_irred_p_ben_or(self.to_gf_dense(f), self.domain.mod, self.domain.dom)

    def gf_irred_p_rabin(self, f):
        return gf_irred_p_rabin(self.to_gf_dense(f), self.domain.mod, self.domain.dom)

    def gf_irreducible_p(self, f):
        return gf_irreducible_p(self.to_gf_dense(f), self.domain.mod, self.domain.dom)

    def gf_sqf_p(self, f):
        return gf_sqf_p(self.to_gf_dense(f), self.domain.mod, self.domain.dom)

    def gf_sqf_part(self, f):
        return self.from_gf_dense(gf_sqf_part(self.to_gf_dense(f), self.domain.mod, self.domain.dom))

    def gf_sqf_list(self, f, all=False):
        coeff, factors = gf_sqf_part(self.to_gf_dense(f), self.domain.mod, self.domain.dom)
        return (coeff, [(self.from_gf_dense(g), k) for g, k in factors])

    def gf_Qmatrix(self, f):
        return gf_Qmatrix(self.to_gf_dense(f), self.domain.mod, self.domain.dom)

    def gf_berlekamp(self, f):
        factors = gf_berlekamp(self.to_gf_dense(f), self.domain.mod, self.domain.dom)
        return [self.from_gf_dense(g) for g in factors]

    def gf_ddf_zassenhaus(self, f):
        factors = gf_ddf_zassenhaus(self.to_gf_dense(f), self.domain.mod, self.domain.dom)
        return [(self.from_gf_dense(g), k) for g, k in factors]

    def gf_edf_zassenhaus(self, f, n):
        factors = gf_edf_zassenhaus(self.to_gf_dense(f), self.domain.mod, self.domain.dom)
        return [self.from_gf_dense(g) for g in factors]

    def gf_ddf_shoup(self, f):
        factors = gf_ddf_shoup(self.to_gf_dense(f), self.domain.mod, self.domain.dom)
        return [(self.from_gf_dense(g), k) for g, k in factors]

    def gf_edf_shoup(self, f, n):
        factors = gf_edf_shoup(self.to_gf_dense(f), self.domain.mod, self.domain.dom)
        return [self.from_gf_dense(g) for g in factors]

    def gf_zassenhaus(self, f):
        factors = gf_zassenhaus(self.to_gf_dense(f), self.domain.mod, self.domain.dom)
        return [self.from_gf_dense(g) for g in factors]

    def gf_shoup(self, f):
        factors = gf_shoup(self.to_gf_dense(f), self.domain.mod, self.domain.dom)
        return [self.from_gf_dense(g) for g in factors]

    def gf_factor_sqf(self, f, method=None):
        coeff, factors = gf_factor_sqf(self.to_gf_dense(f), self.domain.mod, self.domain.dom, method=method)
        return (coeff, [self.from_gf_dense(g) for g in factors])

    def gf_factor(self, f):
        coeff, factors = gf_factor(self.to_gf_dense(f), self.domain.mod, self.domain.dom)
        return (coeff, [(self.from_gf_dense(g), k) for g, k in factors])
#: sympy.polys.densebasic
from sympy.polys.densebasic import dmp_from_dict
from sympy.polys.densebasic import dmp_to_dict
from sympy.polys.densebasic import dup_slice
def dmp_slice(f, m, n, u, K):
    return dmp_slice_in(f, m, n, 0, u, K)
def dmp_slice_in(f, m, n, j, u, K):
    if j < 0 or j > u:
        raise IndexError('-%s <= j < %s expected, got %s' % (u, u, j))
    if not u:
        return dup_slice(f, m, n, K)
    f, g = (dmp_to_dict(f, u), {})
    for monom, coeff in f.items():
        k = monom[j]
        if k < m or k >= n:
            monom = monom[:j] + (0,) + monom[j + 1:]
        if monom in g:
            g[monom] += coeff
        else:
            g[monom] = coeff
    return dmp_from_dict(g, u, K)
#: sympy.polys.domains.expressionrawdomain
from sympy.core.sympify import sympify as sympify
def ExpressionRawDomain__cls__new(self, a):
    return sympify(a)
#: sympy.polys.domains.fractionfield
def FractionField__factorial(self, a):
    return self.dtype(self.domain.factorial(a))
#: sympy.polys.domains.gaussiandomains
def GaussianIntegerRing__normalize(self, d, *args):
    unit = self.canonical_unit(d)
    d *= unit
    args = tuple((a * unit for a in args))
    return (d,) + args if args else d
#: sympy.polys.domains.gmpyintegerring
from sympy.polys.polyerrors import CoercionFailed as CoercionFailed
from sympy.polys.domains.groundtypes import _GMPYInteger as GMPYInteger
from sympy.core.numbers import int_valued as int_valued
def GMPYIntegerRing__from_RealField(K1, a, K0):
    p, q = K0.to_rational(a)
    if q == 1:
        return GMPYInteger(p)
def GMPYIntegerRing__from_ZZ_python(K1, a, K0):
    return GMPYInteger(a)
def GMPYIntegerRing__from_sympy(self, a):
    if a.is_Integer:
        return GMPYInteger(a.p)
    elif int_valued(a):
        return GMPYInteger(int(a))
    else:
        raise CoercionFailed('expected an integer, got %s' % a)
#: sympy.polys.domains.gmpyrationalfield
from sympy.polys.domains.groundtypes import _GMPYRational as GMPYRational
from sympy.external.ntheory import factorial as gmpy_factorial
def GMPYRationalField__factorial(self, a):
    return GMPYRational(gmpy_factorial(int(a)))
def GMPYRationalField__from_GaussianRationalField(K1, a, K0):
    if a.y == 0:
        return GMPYRational(a.x)
def GMPYRationalField__from_ZZ_gmpy(K1, a, K0):
    return GMPYRational(a)
def GMPYRationalField__from_ZZ_python(K1, a, K0):
    return GMPYRational(a)
def GMPYRationalField__rem(self, a, b):
    return self.zero
#: sympy.polys.domains.groundtypes
class _GMPYInteger:

    def __init__(self, obj):
        pass
class _GMPYRational:

    def __init__(self, obj):
        pass
#: sympy.polys.domains.old_fractionfield
def FractionField__factorial(self, a):
    return self.dtype(self.dom.factorial(a))
def FractionField__from_QQ_gmpy(K1, a, K0):
    return K1(K1.dom.convert(a, K0))
def FractionField__from_QQ_python(K1, a, K0):
    return K1(K1.dom.convert(a, K0))
def FractionField__from_RealField(K1, a, K0):
    return K1(K1.dom.convert(a, K0))
def FractionField__from_ZZ(K1, a, K0):
    return K1(K1.dom.convert(a, K0))
def FractionField__from_ZZ_gmpy(K1, a, K0):
    return K1(K1.dom.convert(a, K0))
def FractionField__from_ZZ_python(K1, a, K0):
    return K1(K1.dom.convert(a, K0))
#: sympy.polys.domains.old_polynomialring
from sympy.polys.polyutils import _dict_reorder as _dict_reorder
def PolynomialRingBase__factorial(self, a):
    return self.dtype(self.dom.factorial(a))
def PolynomialRingBase__from_AlgebraicField(K1, a, K0):
    if K1.dom == K0:
        return K1._ground_new(a)
def PolynomialRingBase__from_PolynomialRing(K1, a, K0):
    if K1.gens == K0.symbols:
        if K1.dom == K0.dom:
            return K1(dict(a))
        else:
            convert_dom = lambda c: K1.dom.convert_from(c, K0.dom)
            return K1._from_dict({m: convert_dom(c) for m, c in a.items()})
    else:
        monoms, coeffs = _dict_reorder(a.to_dict(), K0.symbols, K1.gens)
        if K1.dom != K0.dom:
            coeffs = [K1.dom.convert(c, K0.dom) for c in coeffs]
        return K1._from_dict(dict(zip(monoms, coeffs)))
def PolynomialRingBase__from_QQ(K1, a, K0):
    return K1._ground_new(K1.dom.convert(a, K0))
def PolynomialRingBase__from_QQ_gmpy(K1, a, K0):
    return K1._ground_new(K1.dom.convert(a, K0))
def PolynomialRingBase__from_QQ_python(K1, a, K0):
    return K1._ground_new(K1.dom.convert(a, K0))
def PolynomialRingBase__from_RealField(K1, a, K0):
    return K1._ground_new(K1.dom.convert(a, K0))
def PolynomialRingBase__from_ZZ(K1, a, K0):
    return K1._ground_new(K1.dom.convert(a, K0))
def PolynomialRingBase__from_ZZ_gmpy(K1, a, K0):
    return K1._ground_new(K1.dom.convert(a, K0))
def PolynomialRingBase__from_ZZ_python(K1, a, K0):
    return K1._ground_new(K1.dom.convert(a, K0))
#: sympy.polys.domains.realfield
from sympy.external.pythonmpq import PythonMPQ as MPQ
from mpmath.libmp import to_rational as _mpmath_to_rational
def to_rational(s, max_denom, limit=True):
    p, q = _mpmath_to_rational(s._mpf_)
    p = int(p)
    q = int(q)
    if not limit or q <= max_denom:
        return (p, q)
    p0, q0, p1, q1 = (0, 1, 1, 0)
    n, d = (p, q)
    while True:
        a = n // d
        q2 = q0 + a * q1
        if q2 > max_denom:
            break
        p0, q0, p1, q1 = (p1, q1, p0 + a * p1, q2)
        n, d = (d, n - a * d)
    k = (max_denom - q0) // q1
    number = MPQ(p, q)
    bound1 = MPQ(p0 + k * p1, q0 + k * q1)
    bound2 = MPQ(p1, q1)
    if not bound2 or not bound1:
        return (p, q)
    elif abs(bound2 - number) <= abs(bound1 - number):
        return (bound2.numerator, bound2.denominator)
    else:
        return (bound1.numerator, bound1.denominator)
def RealField__to_rational(self, element, limit=True):
    return to_rational(element, self._max_denom, limit=limit)
#: sympy.polys.euclidtools
from sympy.polys.galoistools import gf_crt as gf_crt
from sympy.polys.galoistools import gf_int as gf_int
def _collins_crt(r, R, P, p, K):
    return gf_int(gf_crt([r, R], [P, p], K), P * p)
#: sympy.polys.factortools
from sympy.polys.polyerrors import EvaluationFailed as EvaluationFailed
from sympy.polys.polyerrors import ExtraneousFactors as ExtraneousFactors
from sympy.polys.densebasic import poly_LC as dmp_LC
from sympy.polys.densetools import dmp_eval_tail as dmp_eval_tail
from sympy.polys.densearith import dmp_mul as dmp_mul
from sympy.polys.densearith import dmp_mul_ground as dmp_mul_ground
from sympy.polys.densebasic import dmp_one as dmp_one
from sympy.polys.densearith import dmp_pow as dmp_pow
from sympy.polys.factortools import dmp_zz_wang_non_divisors
from sympy.polys.densebasic import poly_LC as dup_LC
from sympy.polys.densearith import dup_mul_ground as dup_mul_ground
from sympy.polys.densearith import dup_neg as dup_neg
from sympy.polys.densetools import dup_primitive as dup_primitive
from sympy.polys.sqfreetools import dup_sqf_p as dup_sqf_p
def dmp_zz_wang_test_points(f, T, ct, A, u, K):
    if not dmp_eval_tail(dmp_LC(f, K), A, u - 1, K):
        raise EvaluationFailed('no luck')
    g = dmp_eval_tail(f, A, u, K)
    if not dup_sqf_p(g, K):
        raise EvaluationFailed('no luck')
    c, h = dup_primitive(g, K)
    if K.is_negative(dup_LC(h, K)):
        c, h = (-c, dup_neg(h, K))
    v = u - 1
    E = [dmp_eval_tail(t, A, v, K) for t, _ in T]
    D = dmp_zz_wang_non_divisors(E, c, ct, K)
    if D is not None:
        return (c, h, E)
    else:
        raise EvaluationFailed('no luck')
def dmp_zz_wang_lead_coeffs(f, T, cs, E, H, A, u, K):
    C, J, v = ([], [0] * len(E), u - 1)
    for h in H:
        c = dmp_one(v, K)
        d = dup_LC(h, K) * cs
        for i in reversed(range(len(E))):
            k, e, (t, _) = (0, E[i], T[i])
            while not d % e:
                d, k = (d // e, k + 1)
            if k != 0:
                c, J[i] = (dmp_mul(c, dmp_pow(t, k, v, K), v, K), 1)
        C.append(c)
    if not all(J):
        raise ExtraneousFactors
    CC, HH = ([], [])
    for c, h in zip(C, H):
        d = dmp_eval_tail(c, A, v, K)
        lc = dup_LC(h, K)
        if K.is_one(cs):
            cc = lc // d
        else:
            g = K.gcd(lc, d)
            d, cc = (d // g, lc // g)
            h, cs = (dup_mul_ground(h, d, K), cs // d)
        c = dmp_mul_ground(c, cc, v, K)
        CC.append(c)
        HH.append(h)
    if K.is_one(cs):
        return (f, HH, CC)
    CCC, HHH = ([], [])
    for c, h in zip(CC, HH):
        CCC.append(dmp_mul_ground(c, cs, v, K))
        HHH.append(dmp_mul_ground(h, cs, 0, K))
    f = dmp_mul_ground(f, cs ** (len(H) - 1), u, K)
    return (f, HHH, CCC)
def dmp_gf_factor(f, u, K):
    raise NotImplementedError('multivariate polynomials over finite fields')
#: sympy.polys.fields
def FracElement__compose(f, x, a=None):
    raise NotImplementedError
#: sympy.polys.groebnertools
from sympy.polys.groebnertools import Num
from sympy.polys.groebnertools import Polyn
from sympy.polys.groebnertools import Sign
from sympy.polys.groebnertools import lbp
from sympy.polys.groebnertools import sig_cmp
def sig_key(s, order):
    return (-s[1], order(s[0]))
def lbp_cmp(f, g):
    if sig_cmp(Sign(f), Sign(g), Polyn(f).ring.order) == -1:
        return -1
    if Sign(f) == Sign(g):
        if Num(f) > Num(g):
            return -1
    return 1
def cp_cmp(c, d):
    zero = Polyn(c[2]).ring.zero
    c0 = lbp(c[0], zero, Num(c[2]))
    d0 = lbp(d[0], zero, Num(d[2]))
    r = lbp_cmp(c0, d0)
    if r == -1:
        return -1
    if r == 0:
        c1 = lbp(c[3], zero, Num(c[5]))
        d1 = lbp(d[3], zero, Num(d[5]))
        r = lbp_cmp(c1, d1)
        if r == -1:
            return -1
    return 1
#: sympy.polys.matrices.ddm
from itertools import chain as chain
def DDM__flatiter(self):
    return chain.from_iterable(self)
#: sympy.polys.matrices.linsolve
from sympy.polys.matrices.sdm import SDM as SDM
from sympy.polys.constructor import construct_domain as construct_domain
def sympy_dict_to_dm(eqs_coeffs, eqs_rhs, syms):
    elems = set(eqs_rhs).union(*(e.values() for e in eqs_coeffs))
    K, elems_K = construct_domain(elems, field=True, extension=True)
    elem_map = dict(zip(elems, elems_K))
    neqs = len(eqs_coeffs)
    nsyms = len(syms)
    sym2index = dict(zip(syms, range(nsyms)))
    eqsdict = []
    for eq, rhs in zip(eqs_coeffs, eqs_rhs):
        eqdict = {sym2index[s]: elem_map[c] for s, c in eq.items()}
        if rhs:
            eqdict[nsyms] = -elem_map[rhs]
        if eqdict:
            eqsdict.append(eqdict)
    sdm_aug = SDM(enumerate(eqsdict), (neqs, nsyms + 1), K)
    return sdm_aug
#: sympy.polys.matrices.normalforms
def add_columns(m, i, j, a, b, c, d):
    for k in range(len(m)):
        e = m[k][i]
        m[k][i] = a * e + b * m[k][j]
        m[k][j] = c * e + d * m[k][j]
#: sympy.polys.matrices.sdm
from collections import defaultdict as defaultdict
def binop_dict(A, B, fab, fa, fb):
    Anz, Bnz = (set(A), set(B))
    C = {}
    for i in Anz & Bnz:
        Ai, Bi = (A[i], B[i])
        Ci = {}
        Anzi, Bnzi = (set(Ai), set(Bi))
        for j in Anzi & Bnzi:
            Cij = fab(Ai[j], Bi[j])
            if Cij:
                Ci[j] = Cij
        for j in Anzi - Bnzi:
            Cij = fa(Ai[j])
            if Cij:
                Ci[j] = Cij
        for j in Bnzi - Anzi:
            Cij = fb(Bi[j])
            if Cij:
                Ci[j] = Cij
        if Ci:
            C[i] = Ci
    for i in Anz - Bnz:
        Ai = A[i]
        Ci = {}
        for j, Aij in Ai.items():
            Cij = fa(Aij)
            if Cij:
                Ci[j] = Cij
        if Ci:
            C[i] = Ci
    for i in Bnz - Anz:
        Bi = B[i]
        Ci = {}
        for j, Bij in Bi.items():
            Cij = fb(Bij)
            if Cij:
                Ci[j] = Cij
        if Ci:
            C[i] = Ci
    return C
def unop_dict(A, f):
    B = {}
    for i, Ai in A.items():
        Bi = {}
        for j, Aij in Ai.items():
            Bij = f(Aij)
            if Bij:
                Bi[j] = Bij
        if Bi:
            B[i] = Bi
    return B
def sdm_transpose(M):
    MT = {}
    for i, Mi in M.items():
        for j, Mij in Mi.items():
            try:
                MT[j][i] = Mij
            except KeyError:
                MT[j] = {i: Mij}
    return MT
def sdm_dotvec(A, B, K):
    return K.sum((A[j] * B[j] for j in A.keys() & B.keys()))
def sdm_matvecmul(A, B, K):
    C = {}
    for i, Ai in A.items():
        Ci = sdm_dotvec(Ai, B, K)
        if Ci:
            C[i] = Ci
    return C
def sdm_matmul(A, B, K, m, o):
    if K.is_EXRAW:
        return sdm_matmul_exraw(A, B, K, m, o)
    C = {}
    B_knz = set(B)
    for i, Ai in A.items():
        Ci = {}
        Ai_knz = set(Ai)
        for k in Ai_knz & B_knz:
            Aik = Ai[k]
            for j, Bkj in B[k].items():
                Cij = Ci.get(j, None)
                if Cij is not None:
                    Cij = Cij + Aik * Bkj
                    if Cij:
                        Ci[j] = Cij
                    else:
                        Ci.pop(j)
                else:
                    Cij = Aik * Bkj
                    if Cij:
                        Ci[j] = Cij
        if Ci:
            C[i] = Ci
    return C
def sdm_matmul_exraw(A, B, K, m, o):
    zero = K.zero
    C = {}
    B_knz = set(B)
    for i, Ai in A.items():
        Ci_list = defaultdict(list)
        Ai_knz = set(Ai)
        for k in Ai_knz & B_knz:
            Aik = Ai[k]
            if zero * Aik == zero:
                for j, Bkj in B[k].items():
                    Ci_list[j].append(Aik * Bkj)
            else:
                for j in range(o):
                    Ci_list[j].append(Aik * B[k].get(j, zero))
        for k in Ai_knz - B_knz:
            zAik = zero * Ai[k]
            if zAik != zero:
                for j in range(o):
                    Ci_list[j].append(zAik)
        Ci = {}
        for j, Cij_list in Ci_list.items():
            Cij = K.sum(Cij_list)
            if Cij:
                Ci[j] = Cij
        if Ci:
            C[i] = Ci
    for k, Bk in B.items():
        for j, Bkj in Bk.items():
            if zero * Bkj != zero:
                for i in range(m):
                    Aik = A.get(i, {}).get(k, zero)
                    if Aik == zero:
                        Ci = C.get(i, {})
                        Cij = Ci.get(j, zero) + Aik * Bkj
                        if Cij != zero:
                            Ci[j] = Cij
                            C[i] = Ci
                        else:
                            Ci.pop(j, None)
                            if Ci:
                                C[i] = Ci
                            else:
                                C.pop(i, None)
    return C
def sdm_nullspace_from_rref(A, one, ncols, pivots, nonzero_cols):
    nonpivots = sorted(set(range(ncols)) - set(pivots))
    K = []
    for j in nonpivots:
        Kj = {j: one}
        for i in nonzero_cols.get(j, ()):
            Kj[pivots[i]] = -A[i][j]
        K.append(Kj)
    return (K, nonpivots)
def sdm_particular_from_rref(A, ncols, pivots):
    P = {}
    for i, j in enumerate(pivots):
        Ain = A[i].get(ncols - 1, None)
        if Ain is not None:
            P[j] = Ain / A[i][j]
    return P
#: sympy.polys.monomials
from sympy.polys.monomials import monomial_div
def monomial_pow(A, n):
    return tuple([a * n for a in A])
def term_div(a, b, domain):
    a_lm, a_lc = a
    b_lm, b_lc = b
    monom = monomial_div(a_lm, b_lm)
    if domain.is_Field:
        if monom is not None:
            return (monom, domain.quo(a_lc, b_lc))
        else:
            return None
    elif not (monom is None or a_lc % b_lc):
        return (monom, domain.quo(a_lc, b_lc))
    else:
        return None
def Monomial__rebuild(self, exponents, gens=None):
    return self.__class__(exponents, gens or self.gens)
#: sympy.polys.numberfields.galois_resolvents
from sympy.core.symbol import Dummy as Dummy
from mpmath import MPContext as MPContext
from sympy.polys.polytools import Poly as Poly
from sympy.polys.numberfields.galois_resolvents import ResolventException
from sympy.polys.numberfields.galois_resolvents import ZZ
from sympy.core.evalf import _evalf_with_bounded_error as _evalf_with_bounded_error
from sympy.polys.densetools import dup_eval as dup_eval
from sympy.core.evalf import evalf as evalf
from sympy.core.evalf import fastlog as fastlog
from sympy.utilities.lambdify import lambdify as lambdify
from sympy.polys.numberfields.galois_resolvents import lex
from mpmath.libmp import prec_to_dps as prec_to_dps
from sympy.polys.polyroots import preprocess_roots as preprocess_roots
from sympy.core.evalf import quad_to_mpmath as quad_to_mpmath
from sympy.core.symbol import symbols as symbols
from sympy.polys.specialpolys import symmetric_poly as symmetric_poly
from sympy.polys.rings import xring as xring
class Resolvent:

    def __init__(self, F, X, s):
        self.F = F
        self.X = X
        self.s = s
        self.m = len(s)
        self.t = None
        self.r = 0
        for monom, coeff in Poly(F).terms():
            if abs(coeff) != 1:
                raise ResolventException('Resolvent class expects forms with unit coeffs')
            t = sum(monom)
            if t != self.t and self.t is not None:
                raise ResolventException('Resolvent class expects homogeneous forms')
            self.t = t
            self.r += 1
        m, t, r = (self.m, self.t, self.r)
        if not m < r * 2 ** t:
            raise ResolventException('Resolvent class expects m < r*2^t')
        M = symbols('M')
        self.coeff_prec_func = Poly(r ** m * (m * t + 1) * M ** (m * t - 1))
        self.root_prec_func = Poly(r * (t + 1) * M ** (t - 1))
        self.root_lambdas = [lambdify((~s[j])(X), F) for j in range(self.m)]
        Y = symbols('Y')
        R = symbols(' '.join((f'R{i}' for i in range(m))))
        f = 1
        for r in R:
            f *= Y - r
        C = Poly(f, Y).coeffs()
        self.esf_lambdas = [lambdify(R, c) for c in C]

    def get_prec(self, M, target='coeffs'):
        M = max(M, 2)
        f = self.coeff_prec_func if target == 'coeffs' else self.root_prec_func
        r, _, _, _ = evalf(2 * f(M), 1, {})
        return fastlog(r) + 1

    def approximate_roots_of_poly(self, T, target='coeffs'):
        ctx = MPContext()
        coeff, T = preprocess_roots(T)
        coeff = ctx.mpf(str(coeff))
        scaled_roots = T.all_roots(radicals=False)
        approx0 = [coeff * quad_to_mpmath(_evalf_with_bounded_error(r, m=0)) for r in scaled_roots]
        M = max((abs(b) for b in approx0)) + 1
        m = self.get_prec(M, target=target)
        n = fastlog(M._mpf_) + 1
        p = m + n + 1
        ctx.prec = p
        d = prec_to_dps(p)
        approx1 = [r.eval_approx(d, return_mpmath=True) for r in scaled_roots]
        approx1 = [coeff * ctx.mpc(r) for r in approx1]
        return approx1

    @staticmethod
    def round_mpf(a):
        if isinstance(a, int):
            return a
        return ZZ(int(a.context.nint(a)))

    def round_roots_to_integers_for_poly(self, T):
        approx_roots_of_T = self.approximate_roots_of_poly(T, target='roots')
        approx_roots_of_self = [r(*approx_roots_of_T) for r in self.root_lambdas]
        return {i: self.round_mpf(r.real) for i, r in enumerate(approx_roots_of_self) if self.round_mpf(r.imag) == 0}

    def eval_for_poly(self, T, find_integer_root=False):
        approx_roots_of_T = self.approximate_roots_of_poly(T, target='coeffs')
        approx_roots_of_self = [r(*approx_roots_of_T) for r in self.root_lambdas]
        approx_coeffs_of_self = [c(*approx_roots_of_self) for c in self.esf_lambdas]
        R = []
        for c in approx_coeffs_of_self:
            if self.round_mpf(c.imag) != 0:
                raise ResolventException(f'Got non-integer coeff for resolvent: {c}')
            R.append(self.round_mpf(c.real))
        a0, i0 = (None, None)
        if find_integer_root:
            for i, r in enumerate(approx_roots_of_self):
                if self.round_mpf(r.imag) != 0:
                    continue
                if not dup_eval(R, (a := self.round_mpf(r.real)), ZZ):
                    a0, i0 = (a, i)
                    break
        return (R, a0, i0)
def wrap(text, width=80):
    out = ''
    col = 0
    for c in text:
        if c == ' ' and col > width:
            c, col = ('\n', 0)
        else:
            col += 1
        out += c
    return out
def s_vars(n):
    return symbols([f's{i + 1}' for i in range(n)])
def sparse_symmetrize_resolvent_coeffs(F, X, s, verbose=False):
    import time, sys
    root_forms = [F.compose(list(zip(X, sigma(X)))) for sigma in s]
    Y = [Dummy(f'Y{i}') for i in range(len(s))]
    coeff_forms = []
    for i in range(1, len(s) + 1):
        if verbose:
            print('----')
            print(f'Computing symmetric poly of degree {i}...')
            sys.stdout.flush()
        t0 = time.time()
        G = symmetric_poly(i, *Y)
        t1 = time.time()
        if verbose:
            print(f'took {t1 - t0} seconds')
            print('lambdifying...')
            sys.stdout.flush()
        t0 = time.time()
        C = lambdify(Y, (-1) ** i * G)
        t1 = time.time()
        if verbose:
            print(f'took {t1 - t0} seconds')
            sys.stdout.flush()
        coeff_forms.append(C)
    coeffs = []
    for i, f in enumerate(coeff_forms):
        if verbose:
            print('----')
            print(f'Plugging root forms into elem symm poly {i + 1}...')
            sys.stdout.flush()
        t0 = time.time()
        g = f(*root_forms)
        t1 = time.time()
        coeffs.append(g)
        if verbose:
            print(f'took {t1 - t0} seconds')
            sys.stdout.flush()
    symmetrized = []
    symmetrization_times = []
    ss = s_vars(len(X))
    for i, A in list(enumerate(coeffs)):
        if verbose:
            print('-----')
            print(f'Coeff {i + 1}...')
            sys.stdout.flush()
        t0 = time.time()
        B, rem, _ = A.symmetrize()
        t1 = time.time()
        if rem != 0:
            msg = f'Got nonzero remainder {rem} for resolvent (F, X, s) = ({F}, {X}, {s})'
            raise ResolventException(msg)
        B_str = str(B.as_expr(*ss))
        symmetrized.append(B_str)
        symmetrization_times.append(t1 - t0)
        if verbose:
            print(wrap(B_str))
            print(f'took {t1 - t0} seconds')
            sys.stdout.flush()
    return (symmetrized, symmetrization_times)
def define_resolvents():
    from sympy.combinatorics.galois import PGL2F5
    from sympy.combinatorics.permutations import Permutation
    R4, X4 = xring('X0,X1,X2,X3', ZZ, lex)
    X = X4
    F40 = X[0] * X[1] ** 2 + X[1] * X[2] ** 2 + X[2] * X[3] ** 2 + X[3] * X[0] ** 2
    s40 = [Permutation(3), Permutation(3)(0, 1), Permutation(3)(0, 2), Permutation(3)(0, 3), Permutation(3)(1, 2), Permutation(3)(2, 3)]
    F41 = X[0] * X[2] + X[1] * X[3]
    s41 = [Permutation(3), Permutation(3)(0, 1), Permutation(3)(0, 3)]
    R5, X5 = xring('X0,X1,X2,X3,X4', ZZ, lex)
    X = X5
    F51 = X[0] ** 2 * (X[1] * X[4] + X[2] * X[3]) + X[1] ** 2 * (X[2] * X[0] + X[3] * X[4]) + X[2] ** 2 * (X[3] * X[1] + X[4] * X[0]) + X[3] ** 2 * (X[4] * X[2] + X[0] * X[1]) + X[4] ** 2 * (X[0] * X[3] + X[1] * X[2])
    s51 = [Permutation(4), Permutation(4)(0, 1), Permutation(4)(0, 2), Permutation(4)(0, 3), Permutation(4)(0, 4), Permutation(4)(1, 4)]
    R6, X6 = xring('X0,X1,X2,X3,X4,X5', ZZ, lex)
    X = X6
    H = PGL2F5()
    term0 = X[0] ** 2 * X[5] ** 2 * (X[1] * X[4] + X[2] * X[3])
    terms = {term0.compose(list(zip(X, s(X)))) for s in H.elements}
    F61 = sum(terms)
    s61 = [Permutation(5)] + [Permutation(5)(0, n) for n in range(1, 6)]
    F62 = X[0] * X[1] * X[2] + X[3] * X[4] * X[5]
    s62 = [Permutation(5)] + [Permutation(5)(i, j + 3) for i in range(3) for j in range(3)]
    return {(4, 0): (F40, X4, s40), (4, 1): (F41, X4, s41), (5, 1): (F51, X5, s51), (6, 1): (F61, X6, s61), (6, 2): (F62, X6, s62)}
def generate_lambda_lookup(verbose=False, trial_run=False):
    jobs = define_resolvents()
    lambda_lists = {}
    total_time = 0
    time_for_61 = 0
    time_for_61_last = 0
    for k, (F, X, s) in jobs.items():
        symmetrized, times = sparse_symmetrize_resolvent_coeffs(F, X, s, verbose=verbose)
        total_time += sum(times)
        if k == (6, 1):
            time_for_61 = sum(times)
            time_for_61_last = times[-1]
        sv = s_vars(len(X))
        head = f"lambda {', '.join((str(v) for v in sv))}:"
        lambda_lists[k] = ',\n        '.join([f'{head} ({wrap(f)})' for f in symmetrized])
        if trial_run:
            break
    table = f'# This table was generated by a call to\n# `sympy.polys.numberfields.galois_resolvents.generate_lambda_lookup()`.\n# The entire job took {total_time:.2f}s.\n# Of this, Case (6, 1) took {time_for_61:.2f}s.\n# The final polynomial of Case (6, 1) alone took {time_for_61_last:.2f}s.\nresolvent_coeff_lambdas = {{\n'
    for k, L in lambda_lists.items():
        table += f'    {k}: [\n'
        table += '        ' + L + '\n'
        table += '    ],\n'
    table += '}\n'
    return table
#: sympy.polys.numberfields.galoisgroups
from sympy.polys.polytools import Poly as Poly
from sympy.polys.numberfields.galoisgroups import ZZ
from sympy.polys.euclidtools import dup_discriminant as dup_discriminant
from sympy.ntheory.primetest import is_square as is_square
def has_square_disc(T):
    d = T.discriminant() if isinstance(T, Poly) else dup_discriminant(T, ZZ)
    return is_square(d)
#: sympy.polys.partfrac
from sympy.core.symbol import Dummy as Dummy
from sympy.core.function import Function as Function
from sympy.core.function import Lambda as Lambda
from sympy.polys.polytools import Poly as Poly
from sympy.polys.partfrac import apart_list
from sympy.polys.partfrac import assemble_partfrac_list
from sympy.polys.polytools import cancel as cancel
def apart_full_decomposition(P, Q):
    return assemble_partfrac_list(apart_list(P / Q, P.gens[0]))
def apart_list_full_decomposition(P, Q, dummygen):
    P_orig, Q_orig, x, U = (P, Q, P.gen, [])
    u = Function('u')(x)
    a = Dummy('a')
    partial = []
    for d, n in Q.sqf_list_include(all=True):
        b = d.as_expr()
        U += [u.diff(x, n - 1)]
        h = cancel(P_orig / Q_orig.quo(d ** n)) / u ** n
        H, subs = ([h], [])
        for j in range(1, n):
            H += [H[-1].diff(x) / j]
        for j in range(1, n + 1):
            subs += [(U[j - 1], b.diff(x, j) / j)]
        for j in range(0, n):
            P, Q = cancel(H[j]).as_numer_denom()
            for i in range(0, j + 1):
                P = P.subs(*subs[j - i])
            Q = Q.subs(*subs[0])
            P = Poly(P, x)
            Q = Poly(Q, x)
            G = P.gcd(d)
            D = d.quo(G)
            B, g = Q.half_gcdex(D)
            b = (P * B.quo(g)).rem(D)
            Dw = D.subs(x, next(dummygen))
            numer = Lambda(a, b.as_expr().subs(x, a))
            denom = Lambda(a, x - a)
            exponent = n - j
            partial.append((Dw, numer, denom, exponent))
    return partial
#: sympy.polys.polyclasses
from sympy.polys.polyclasses import ANP
from sympy.polys.polyclasses import DMF
from sympy.polys.polyclasses import DMP
from sympy.polys.polyerrors import UnificationFailed as UnificationFailed
from sympy.polys.euclidtools import dmp_cancel as dmp_cancel
from sympy.polys.densebasic import dmp_convert as dmp_convert
from sympy.polys.densebasic import dmp_normal as dmp_normal
from sympy.polys.densebasic import dup_normal as dup_normal
def init_normal_DMF(num, den, lev, dom):
    return DMF(dmp_normal(num, lev, dom), dmp_normal(den, lev, dom), dom, lev)
def init_normal_ANP(rep, mod, dom):
    return ANP(dup_normal(rep, dom), dup_normal(mod, dom), dom)
def DMF__frac_unify(f, g):
    if not isinstance(g, DMF) or f.lev != g.lev:
        raise UnificationFailed('Cannot unify %s with %s' % (f, g))
    if f.dom == g.dom:
        return (f.lev, f.dom, f.per, (f.num, f.den), (g.num, g.den))
    else:
        lev, dom = (f.lev, f.dom.unify(g.dom))
        F = (dmp_convert(f.num, lev, f.dom, dom), dmp_convert(f.den, lev, f.dom, dom))
        G = (dmp_convert(g.num, lev, g.dom, dom), dmp_convert(g.den, lev, g.dom, dom))

        def per(num, den, cancel=True, kill=False, lev=lev):
            if kill:
                if not lev:
                    return num / den
                else:
                    lev = lev - 1
            if cancel:
                num, den = dmp_cancel(num, den, lev, dom)
            return f.__class__.new((num, den), dom, lev)
        return (lev, dom, per, F, G)
def DMF__poly_unify(f, g):
    if not isinstance(g, DMP) or f.lev != g.lev:
        raise UnificationFailed('Cannot unify %s with %s' % (f, g))
    if f.dom == g.dom:
        return (f.lev, f.dom, f.per, (f.num, f.den), g._rep)
    else:
        lev, dom = (f.lev, f.dom.unify(g.dom))
        F = (dmp_convert(f.num, lev, f.dom, dom), dmp_convert(f.den, lev, f.dom, dom))
        G = dmp_convert(g._rep, lev, g.dom, dom)

        def per(num, den, cancel=True, kill=False, lev=lev):
            if kill:
                if not lev:
                    return num / den
                else:
                    lev = lev - 1
            if cancel:
                num, den = dmp_cancel(num, den, lev, dom)
            return f.__class__.new((num, den), dom, lev)
        return (lev, dom, per, F, G)
def DMP__cls__from_monoms_coeffs(cls, monoms, coeffs, lev, dom):
    return cls(dict(list(zip(monoms, coeffs))), dom, lev)
#: sympy.polys.polyerrors
def BasePolynomialError__new(self, *args):
    raise NotImplementedError('abstract base class')
#: sympy.polys.polyquinticconst
from sympy.polys.polyquinticconst import I
from sympy.core.evalf import N as N
from sympy.polys.polytools import Poly as Poly
from sympy.core.numbers import Rational as Rational
from sympy.functions.elementary.miscellaneous import sqrt as sqrt
from sympy.polys.polyquinticconst import x
class PolyQuintic:

    def __init__(self, poly):
        _, _, self.p, self.q, self.r, self.s = poly.all_coeffs()
        self.zeta1 = Rational(-1, 4) + sqrt(5) / 4 + I * sqrt(sqrt(5) / 8 + Rational(5, 8))
        self.zeta2 = -sqrt(5) / 4 - Rational(1, 4) + I * sqrt(-sqrt(5) / 8 + Rational(5, 8))
        self.zeta3 = -sqrt(5) / 4 - Rational(1, 4) - I * sqrt(-sqrt(5) / 8 + Rational(5, 8))
        self.zeta4 = Rational(-1, 4) + sqrt(5) / 4 - I * sqrt(sqrt(5) / 8 + Rational(5, 8))

    @property
    def f20(self):
        p, q, r, s = (self.p, self.q, self.r, self.s)
        f20 = q ** 8 - 13 * p * q ** 6 * r + p ** 5 * q ** 2 * r ** 2 + 65 * p ** 2 * q ** 4 * r ** 2 - 4 * p ** 6 * r ** 3 - 128 * p ** 3 * q ** 2 * r ** 3 + 17 * q ** 4 * r ** 3 + 48 * p ** 4 * r ** 4 - 16 * p * q ** 2 * r ** 4 - 192 * p ** 2 * r ** 5 + 256 * r ** 6 - 4 * p ** 5 * q ** 3 * s - 12 * p ** 2 * q ** 5 * s + 18 * p ** 6 * q * r * s + 12 * p ** 3 * q ** 3 * r * s - 124 * q ** 5 * r * s + 196 * p ** 4 * q * r ** 2 * s + 590 * p * q ** 3 * r ** 2 * s - 160 * p ** 2 * q * r ** 3 * s - 1600 * q * r ** 4 * s - 27 * p ** 7 * s ** 2 - 150 * p ** 4 * q ** 2 * s ** 2 - 125 * p * q ** 4 * s ** 2 - 99 * p ** 5 * r * s ** 2 - 725 * p ** 2 * q ** 2 * r * s ** 2 + 1200 * p ** 3 * r ** 2 * s ** 2 + 3250 * q ** 2 * r ** 2 * s ** 2 - 2000 * p * r ** 3 * s ** 2 - 1250 * p * q * r * s ** 3 + 3125 * p ** 2 * s ** 4 - 9375 * r * s ** 4 - (2 * p * q ** 6 - 19 * p ** 2 * q ** 4 * r + 51 * p ** 3 * q ** 2 * r ** 2 - 3 * q ** 4 * r ** 2 - 32 * p ** 4 * r ** 3 - 76 * p * q ** 2 * r ** 3 + 256 * p ** 2 * r ** 4 - 512 * r ** 5 + 31 * p ** 3 * q ** 3 * s + 58 * q ** 5 * s - 117 * p ** 4 * q * r * s - 105 * p * q ** 3 * r * s - 260 * p ** 2 * q * r ** 2 * s + 2400 * q * r ** 3 * s + 108 * p ** 5 * s ** 2 + 325 * p ** 2 * q ** 2 * s ** 2 - 525 * p ** 3 * r * s ** 2 - 2750 * q ** 2 * r * s ** 2 + 500 * p * r ** 2 * s ** 2 - 625 * p * q * s ** 3 + 3125 * s ** 4) * x + (p ** 2 * q ** 4 - 6 * p ** 3 * q ** 2 * r - 8 * q ** 4 * r + 9 * p ** 4 * r ** 2 + 76 * p * q ** 2 * r ** 2 - 136 * p ** 2 * r ** 3 + 400 * r ** 4 - 50 * p * q ** 3 * s + 90 * p ** 2 * q * r * s - 1400 * q * r ** 2 * s + 625 * q ** 2 * s ** 2 + 500 * p * r * s ** 2) * x ** 2 - (2 * q ** 4 - 21 * p * q ** 2 * r + 40 * p ** 2 * r ** 2 - 160 * r ** 3 + 15 * p ** 2 * q * s + 400 * q * r * s - 125 * p * s ** 2) * x ** 3 + (2 * p * q ** 2 - 6 * p ** 2 * r + 40 * r ** 2 - 50 * q * s) * x ** 4 + 8 * r * x ** 5 + x ** 6
        return Poly(f20, x)

    @property
    def b(self):
        p, q, r, s = (self.p, self.q, self.r, self.s)
        b = ([], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0])
        b[1][5] = 100 * p ** 7 * q ** 7 + 2175 * p ** 4 * q ** 9 + 10500 * p * q ** 11 - 1100 * p ** 8 * q ** 5 * r - 27975 * p ** 5 * q ** 7 * r - 152950 * p ** 2 * q ** 9 * r + 4125 * p ** 9 * q ** 3 * r ** 2 + 128875 * p ** 6 * q ** 5 * r ** 2 + 830525 * p ** 3 * q ** 7 * r ** 2 - 59450 * q ** 9 * r ** 2 - 5400 * p ** 10 * q * r ** 3 - 243800 * p ** 7 * q ** 3 * r ** 3 - 2082650 * p ** 4 * q ** 5 * r ** 3 + 333925 * p * q ** 7 * r ** 3 + 139200 * p ** 8 * q * r ** 4 + 2406000 * p ** 5 * q ** 3 * r ** 4 + 122600 * p ** 2 * q ** 5 * r ** 4 - 1254400 * p ** 6 * q * r ** 5 - 3776000 * p ** 3 * q ** 3 * r ** 5 - 1832000 * q ** 5 * r ** 5 + 4736000 * p ** 4 * q * r ** 6 + 6720000 * p * q ** 3 * r ** 6 - 6400000 * p ** 2 * q * r ** 7 + 900 * p ** 9 * q ** 4 * s + 37400 * p ** 6 * q ** 6 * s + 281625 * p ** 3 * q ** 8 * s + 435000 * q ** 10 * s - 6750 * p ** 10 * q ** 2 * r * s - 322300 * p ** 7 * q ** 4 * r * s - 2718575 * p ** 4 * q ** 6 * r * s - 4214250 * p * q ** 8 * r * s + 16200 * p ** 11 * r ** 2 * s + 859275 * p ** 8 * q ** 2 * r ** 2 * s + 8925475 * p ** 5 * q ** 4 * r ** 2 * s + 14427875 * p ** 2 * q ** 6 * r ** 2 * s - 453600 * p ** 9 * r ** 3 * s - 10038400 * p ** 6 * q ** 2 * r ** 3 * s - 17397500 * p ** 3 * q ** 4 * r ** 3 * s + 11333125 * q ** 6 * r ** 3 * s + 4451200 * p ** 7 * r ** 4 * s + 15850000 * p ** 4 * q ** 2 * r ** 4 * s - 34000000 * p * q ** 4 * r ** 4 * s - 17984000 * p ** 5 * r ** 5 * s + 10000000 * p ** 2 * q ** 2 * r ** 5 * s + 25600000 * p ** 3 * r ** 6 * s + 8000000 * q ** 2 * r ** 6 * s - 6075 * p ** 11 * q * s ** 2 + 83250 * p ** 8 * q ** 3 * s ** 2 + 1282500 * p ** 5 * q ** 5 * s ** 2 + 2862500 * p ** 2 * q ** 7 * s ** 2 - 724275 * p ** 9 * q * r * s ** 2 - 9807250 * p ** 6 * q ** 3 * r * s ** 2 - 28374375 * p ** 3 * q ** 5 * r * s ** 2 - 22212500 * q ** 7 * r * s ** 2 + 8982000 * p ** 7 * q * r ** 2 * s ** 2 + 39600000 * p ** 4 * q ** 3 * r ** 2 * s ** 2 + 61746875 * p * q ** 5 * r ** 2 * s ** 2 + 1010000 * p ** 5 * q * r ** 3 * s ** 2 + 1000000 * p ** 2 * q ** 3 * r ** 3 * s ** 2 - 78000000 * p ** 3 * q * r ** 4 * s ** 2 - 30000000 * q ** 3 * r ** 4 * s ** 2 - 80000000 * p * q * r ** 5 * s ** 2 + 759375 * p ** 10 * s ** 3 + 9787500 * p ** 7 * q ** 2 * s ** 3 + 39062500 * p ** 4 * q ** 4 * s ** 3 + 52343750 * p * q ** 6 * s ** 3 - 12301875 * p ** 8 * r * s ** 3 - 98175000 * p ** 5 * q ** 2 * r * s ** 3 - 225078125 * p ** 2 * q ** 4 * r * s ** 3 + 54900000 * p ** 6 * r ** 2 * s ** 3 + 310000000 * p ** 3 * q ** 2 * r ** 2 * s ** 3 + 7890625 * q ** 4 * r ** 2 * s ** 3 - 51250000 * p ** 4 * r ** 3 * s ** 3 + 420000000 * p * q ** 2 * r ** 3 * s ** 3 - 110000000 * p ** 2 * r ** 4 * s ** 3 + 200000000 * r ** 5 * s ** 3 - 2109375 * p ** 6 * q * s ** 4 + 21093750 * p ** 3 * q ** 3 * s ** 4 + 89843750 * q ** 5 * s ** 4 - 182343750 * p ** 4 * q * r * s ** 4 - 733203125 * p * q ** 3 * r * s ** 4 + 196875000 * p ** 2 * q * r ** 2 * s ** 4 - 1125000000 * q * r ** 3 * s ** 4 + 158203125 * p ** 5 * s ** 5 + 566406250 * p ** 2 * q ** 2 * s ** 5 - 101562500 * p ** 3 * r * s ** 5 + 1669921875 * q ** 2 * r * s ** 5 - 1250000000 * p * r ** 2 * s ** 5 + 1220703125 * p * q * s ** 6 - 6103515625 * s ** 7
        b[1][4] = -1000 * p ** 5 * q ** 7 - 7250 * p ** 2 * q ** 9 + 10800 * p ** 6 * q ** 5 * r + 96900 * p ** 3 * q ** 7 * r + 52500 * q ** 9 * r - 37400 * p ** 7 * q ** 3 * r ** 2 - 470850 * p ** 4 * q ** 5 * r ** 2 - 640600 * p * q ** 7 * r ** 2 + 39600 * p ** 8 * q * r ** 3 + 983600 * p ** 5 * q ** 3 * r ** 3 + 2848100 * p ** 2 * q ** 5 * r ** 3 - 814400 * p ** 6 * q * r ** 4 - 6076000 * p ** 3 * q ** 3 * r ** 4 - 2308000 * q ** 5 * r ** 4 + 5024000 * p ** 4 * q * r ** 5 + 9680000 * p * q ** 3 * r ** 5 - 9600000 * p ** 2 * q * r ** 6 - 13800 * p ** 7 * q ** 4 * s - 94650 * p ** 4 * q ** 6 * s + 26500 * p * q ** 8 * s + 86400 * p ** 8 * q ** 2 * r * s + 816500 * p ** 5 * q ** 4 * r * s + 257500 * p ** 2 * q ** 6 * r * s - 91800 * p ** 9 * r ** 2 * s - 1853700 * p ** 6 * q ** 2 * r ** 2 * s - 630000 * p ** 3 * q ** 4 * r ** 2 * s + 8971250 * q ** 6 * r ** 2 * s + 2071200 * p ** 7 * r ** 3 * s + 7240000 * p ** 4 * q ** 2 * r ** 3 * s - 29375000 * p * q ** 4 * r ** 3 * s - 14416000 * p ** 5 * r ** 4 * s + 5200000 * p ** 2 * q ** 2 * r ** 4 * s + 30400000 * p ** 3 * r ** 5 * s + 12000000 * q ** 2 * r ** 5 * s - 64800 * p ** 9 * q * s ** 2 - 567000 * p ** 6 * q ** 3 * s ** 2 - 1655000 * p ** 3 * q ** 5 * s ** 2 - 6987500 * q ** 7 * s ** 2 - 337500 * p ** 7 * q * r * s ** 2 - 8462500 * p ** 4 * q ** 3 * r * s ** 2 + 5812500 * p * q ** 5 * r * s ** 2 + 24930000 * p ** 5 * q * r ** 2 * s ** 2 + 69125000 * p ** 2 * q ** 3 * r ** 2 * s ** 2 - 103500000 * p ** 3 * q * r ** 3 * s ** 2 - 30000000 * q ** 3 * r ** 3 * s ** 2 - 90000000 * p * q * r ** 4 * s ** 2 + 708750 * p ** 8 * s ** 3 + 5400000 * p ** 5 * q ** 2 * s ** 3 - 8906250 * p ** 2 * q ** 4 * s ** 3 - 18562500 * p ** 6 * r * s ** 3 + 625000 * p ** 3 * q ** 2 * r * s ** 3 - 29687500 * q ** 4 * r * s ** 3 + 75000000 * p ** 4 * r ** 2 * s ** 3 + 416250000 * p * q ** 2 * r ** 2 * s ** 3 - 60000000 * p ** 2 * r ** 3 * s ** 3 + 300000000 * r ** 4 * s ** 3 - 71718750 * p ** 4 * q * s ** 4 - 189062500 * p * q ** 3 * s ** 4 - 210937500 * p ** 2 * q * r * s ** 4 - 1187500000 * q * r ** 2 * s ** 4 + 187500000 * p ** 3 * s ** 5 + 800781250 * q ** 2 * s ** 5 + 390625000 * p * r * s ** 5
        b[1][3] = 500 * p ** 6 * q ** 5 + 6350 * p ** 3 * q ** 7 + 19800 * q ** 9 - 3750 * p ** 7 * q ** 3 * r - 65100 * p ** 4 * q ** 5 * r - 264950 * p * q ** 7 * r + 6750 * p ** 8 * q * r ** 2 + 209050 * p ** 5 * q ** 3 * r ** 2 + 1217250 * p ** 2 * q ** 5 * r ** 2 - 219000 * p ** 6 * q * r ** 3 - 2510000 * p ** 3 * q ** 3 * r ** 3 - 1098500 * q ** 5 * r ** 3 + 2068000 * p ** 4 * q * r ** 4 + 5060000 * p * q ** 3 * r ** 4 - 5200000 * p ** 2 * q * r ** 5 + 6750 * p ** 8 * q ** 2 * s + 96350 * p ** 5 * q ** 4 * s + 346000 * p ** 2 * q ** 6 * s - 20250 * p ** 9 * r * s - 459900 * p ** 6 * q ** 2 * r * s - 1828750 * p ** 3 * q ** 4 * r * s + 2930000 * q ** 6 * r * s + 594000 * p ** 7 * r ** 2 * s + 4301250 * p ** 4 * q ** 2 * r ** 2 * s - 10906250 * p * q ** 4 * r ** 2 * s - 5252000 * p ** 5 * r ** 3 * s + 1450000 * p ** 2 * q ** 2 * r ** 3 * s + 12800000 * p ** 3 * r ** 4 * s + 6500000 * q ** 2 * r ** 4 * s - 74250 * p ** 7 * q * s ** 2 - 1418750 * p ** 4 * q ** 3 * s ** 2 - 5956250 * p * q ** 5 * s ** 2 + 4297500 * p ** 5 * q * r * s ** 2 + 29906250 * p ** 2 * q ** 3 * r * s ** 2 - 31500000 * p ** 3 * q * r ** 2 * s ** 2 - 12500000 * q ** 3 * r ** 2 * s ** 2 - 35000000 * p * q * r ** 3 * s ** 2 - 1350000 * p ** 6 * s ** 3 - 6093750 * p ** 3 * q ** 2 * s ** 3 - 17500000 * q ** 4 * s ** 3 + 7031250 * p ** 4 * r * s ** 3 + 127812500 * p * q ** 2 * r * s ** 3 - 18750000 * p ** 2 * r ** 2 * s ** 3 + 162500000 * r ** 3 * s ** 3 - 107812500 * p ** 2 * q * s ** 4 - 460937500 * q * r * s ** 4 + 214843750 * p * s ** 5
        b[1][2] = -1950 * p ** 4 * q ** 5 - 14100 * p * q ** 7 + 14350 * p ** 5 * q ** 3 * r + 125600 * p ** 2 * q ** 5 * r - 27900 * p ** 6 * q * r ** 2 - 402250 * p ** 3 * q ** 3 * r ** 2 - 288250 * q ** 5 * r ** 2 + 436000 * p ** 4 * q * r ** 3 + 1345000 * p * q ** 3 * r ** 3 - 1400000 * p ** 2 * q * r ** 4 - 9450 * p ** 6 * q ** 2 * s + 1250 * p ** 3 * q ** 4 * s + 465000 * q ** 6 * s + 49950 * p ** 7 * r * s + 302500 * p ** 4 * q ** 2 * r * s - 1718750 * p * q ** 4 * r * s - 834000 * p ** 5 * r ** 2 * s - 437500 * p ** 2 * q ** 2 * r ** 2 * s + 3100000 * p ** 3 * r ** 3 * s + 1750000 * q ** 2 * r ** 3 * s + 292500 * p ** 5 * q * s ** 2 + 1937500 * p ** 2 * q ** 3 * s ** 2 - 3343750 * p ** 3 * q * r * s ** 2 - 1875000 * q ** 3 * r * s ** 2 - 8125000 * p * q * r ** 2 * s ** 2 + 1406250 * p ** 4 * s ** 3 + 12343750 * p * q ** 2 * s ** 3 - 5312500 * p ** 2 * r * s ** 3 + 43750000 * r ** 2 * s ** 3 - 74218750 * q * s ** 4
        b[1][1] = 300 * p ** 5 * q ** 3 + 2150 * p ** 2 * q ** 5 - 1350 * p ** 6 * q * r - 21500 * p ** 3 * q ** 3 * r - 61500 * q ** 5 * r + 42000 * p ** 4 * q * r ** 2 + 290000 * p * q ** 3 * r ** 2 - 300000 * p ** 2 * q * r ** 3 + 4050 * p ** 7 * s + 45000 * p ** 4 * q ** 2 * s + 125000 * p * q ** 4 * s - 108000 * p ** 5 * r * s - 643750 * p ** 2 * q ** 2 * r * s + 700000 * p ** 3 * r ** 2 * s + 375000 * q ** 2 * r ** 2 * s + 93750 * p ** 3 * q * s ** 2 + 312500 * q ** 3 * s ** 2 - 1875000 * p * q * r * s ** 2 + 1406250 * p ** 2 * s ** 3 + 9375000 * r * s ** 3
        b[1][0] = -1250 * p ** 3 * q ** 3 - 9000 * q ** 5 + 4500 * p ** 4 * q * r + 46250 * p * q ** 3 * r - 50000 * p ** 2 * q * r ** 2 - 6750 * p ** 5 * s - 43750 * p ** 2 * q ** 2 * s + 75000 * p ** 3 * r * s + 62500 * q ** 2 * r * s - 156250 * p * q * s ** 2 + 1562500 * s ** 3
        b[2][5] = 200 * p ** 6 * q ** 11 - 250 * p ** 3 * q ** 13 - 10800 * q ** 15 - 3900 * p ** 7 * q ** 9 * r - 3325 * p ** 4 * q ** 11 * r + 181800 * p * q ** 13 * r + 26950 * p ** 8 * q ** 7 * r ** 2 + 69625 * p ** 5 * q ** 9 * r ** 2 - 1214450 * p ** 2 * q ** 11 * r ** 2 - 78725 * p ** 9 * q ** 5 * r ** 3 - 368675 * p ** 6 * q ** 7 * r ** 3 + 4166325 * p ** 3 * q ** 9 * r ** 3 + 1131100 * q ** 11 * r ** 3 + 73400 * p ** 10 * q ** 3 * r ** 4 + 661950 * p ** 7 * q ** 5 * r ** 4 - 9151950 * p ** 4 * q ** 7 * r ** 4 - 16633075 * p * q ** 9 * r ** 4 + 36000 * p ** 11 * q * r ** 5 + 135600 * p ** 8 * q ** 3 * r ** 5 + 17321400 * p ** 5 * q ** 5 * r ** 5 + 85338300 * p ** 2 * q ** 7 * r ** 5 - 832000 * p ** 9 * q * r ** 6 - 21379200 * p ** 6 * q ** 3 * r ** 6 - 176044000 * p ** 3 * q ** 5 * r ** 6 - 1410000 * q ** 7 * r ** 6 + 6528000 * p ** 7 * q * r ** 7 + 129664000 * p ** 4 * q ** 3 * r ** 7 + 47344000 * p * q ** 5 * r ** 7 - 21504000 * p ** 5 * q * r ** 8 - 115200000 * p ** 2 * q ** 3 * r ** 8 + 25600000 * p ** 3 * q * r ** 9 + 64000000 * q ** 3 * r ** 9 + 15700 * p ** 8 * q ** 8 * s + 120525 * p ** 5 * q ** 10 * s + 113250 * p ** 2 * q ** 12 * s - 196900 * p ** 9 * q ** 6 * r * s - 1776925 * p ** 6 * q ** 8 * r * s - 3062475 * p ** 3 * q ** 10 * r * s - 4153500 * q ** 12 * r * s + 857925 * p ** 10 * q ** 4 * r ** 2 * s + 10562775 * p ** 7 * q ** 6 * r ** 2 * s + 34866250 * p ** 4 * q ** 8 * r ** 2 * s + 73486750 * p * q ** 10 * r ** 2 * s - 1333800 * p ** 11 * q ** 2 * r ** 3 * s - 29212625 * p ** 8 * q ** 4 * r ** 3 * s - 168729675 * p ** 5 * q ** 6 * r ** 3 * s - 427230750 * p ** 2 * q ** 8 * r ** 3 * s + 108000 * p ** 12 * r ** 4 * s + 30384200 * p ** 9 * q ** 2 * r ** 4 * s + 324535100 * p ** 6 * q ** 4 * r ** 4 * s + 952666750 * p ** 3 * q ** 6 * r ** 4 * s - 38076875 * q ** 8 * r ** 4 * s - 4296000 * p ** 10 * r ** 5 * s - 213606400 * p ** 7 * q ** 2 * r ** 5 * s - 842060000 * p ** 4 * q ** 4 * r ** 5 * s - 95285000 * p * q ** 6 * r ** 5 * s + 61184000 * p ** 8 * r ** 6 * s + 567520000 * p ** 5 * q ** 2 * r ** 6 * s + 547000000 * p ** 2 * q ** 4 * r ** 6 * s - 390912000 * p ** 6 * r ** 7 * s - 812800000 * p ** 3 * q ** 2 * r ** 7 * s - 924000000 * q ** 4 * r ** 7 * s + 1152000000 * p ** 4 * r ** 8 * s + 800000000 * p * q ** 2 * r ** 8 * s - 1280000000 * p ** 2 * r ** 9 * s + 141750 * p ** 10 * q ** 5 * s ** 2 - 31500 * p ** 7 * q ** 7 * s ** 2 - 11325000 * p ** 4 * q ** 9 * s ** 2 - 31687500 * p * q ** 11 * s ** 2 - 1293975 * p ** 11 * q ** 3 * r * s ** 2 - 4803800 * p ** 8 * q ** 5 * r * s ** 2 + 71398250 * p ** 5 * q ** 7 * r * s ** 2 + 227625000 * p ** 2 * q ** 9 * r * s ** 2 + 3256200 * p ** 12 * q * r ** 2 * s ** 2 + 43870125 * p ** 9 * q ** 3 * r ** 2 * s ** 2 + 64581500 * p ** 6 * q ** 5 * r ** 2 * s ** 2 + 56090625 * p ** 3 * q ** 7 * r ** 2 * s ** 2 + 260218750 * q ** 9 * r ** 2 * s ** 2 - 74610000 * p ** 10 * q * r ** 3 * s ** 2 - 662186500 * p ** 7 * q ** 3 * r ** 3 * s ** 2 - 1987747500 * p ** 4 * q ** 5 * r ** 3 * s ** 2 - 811928125 * p * q ** 7 * r ** 3 * s ** 2 + 471286000 * p ** 8 * q * r ** 4 * s ** 2 + 2106040000 * p ** 5 * q ** 3 * r ** 4 * s ** 2 + 792687500 * p ** 2 * q ** 5 * r ** 4 * s ** 2 - 135120000 * p ** 6 * q * r ** 5 * s ** 2 + 2479000000 * p ** 3 * q ** 3 * r ** 5 * s ** 2 + 5242250000 * q ** 5 * r ** 5 * s ** 2 - 6400000000 * p ** 4 * q * r ** 6 * s ** 2 - 8620000000 * p * q ** 3 * r ** 6 * s ** 2 + 13280000000 * p ** 2 * q * r ** 7 * s ** 2 + 1600000000 * q * r ** 8 * s ** 2 + 273375 * p ** 12 * q ** 2 * s ** 3 - 13612500 * p ** 9 * q ** 4 * s ** 3 - 177250000 * p ** 6 * q ** 6 * s ** 3 - 511015625 * p ** 3 * q ** 8 * s ** 3 - 320937500 * q ** 10 * s ** 3 - 2770200 * p ** 13 * r * s ** 3 + 12595500 * p ** 10 * q ** 2 * r * s ** 3 + 543950000 * p ** 7 * q ** 4 * r * s ** 3 + 1612281250 * p ** 4 * q ** 6 * r * s ** 3 + 968125000 * p * q ** 8 * r * s ** 3 + 77031000 * p ** 11 * r ** 2 * s ** 3 + 373218750 * p ** 8 * q ** 2 * r ** 2 * s ** 3 + 1839765625 * p ** 5 * q ** 4 * r ** 2 * s ** 3 + 1818515625 * p ** 2 * q ** 6 * r ** 2 * s ** 3 - 776745000 * p ** 9 * r ** 3 * s ** 3 - 6861075000 * p ** 6 * q ** 2 * r ** 3 * s ** 3 - 20014531250 * p ** 3 * q ** 4 * r ** 3 * s ** 3 - 13747812500 * q ** 6 * r ** 3 * s ** 3 + 3768000000 * p ** 7 * r ** 4 * s ** 3 + 35365000000 * p ** 4 * q ** 2 * r ** 4 * s ** 3 + 34441875000 * p * q ** 4 * r ** 4 * s ** 3 - 9628000000 * p ** 5 * r ** 5 * s ** 3 - 63230000000 * p ** 2 * q ** 2 * r ** 5 * s ** 3 + 13600000000 * p ** 3 * r ** 6 * s ** 3 - 15000000000 * q ** 2 * r ** 6 * s ** 3 - 10400000000 * p * r ** 7 * s ** 3 - 45562500 * p ** 11 * q * s ** 4 - 525937500 * p ** 8 * q ** 3 * s ** 4 - 1364218750 * p ** 5 * q ** 5 * s ** 4 - 1382812500 * p ** 2 * q ** 7 * s ** 4 + 572062500 * p ** 9 * q * r * s ** 4 + 2473515625 * p ** 6 * q ** 3 * r * s ** 4 + 13192187500 * p ** 3 * q ** 5 * r * s ** 4 + 12703125000 * q ** 7 * r * s ** 4 - 451406250 * p ** 7 * q * r ** 2 * s ** 4 - 18153906250 * p ** 4 * q ** 3 * r ** 2 * s ** 4 - 36908203125 * p * q ** 5 * r ** 2 * s ** 4 - 9069375000 * p ** 5 * q * r ** 3 * s ** 4 + 79957812500 * p ** 2 * q ** 3 * r ** 3 * s ** 4 + 5512500000 * p ** 3 * q * r ** 4 * s ** 4 + 50656250000 * q ** 3 * r ** 4 * s ** 4 + 74750000000 * p * q * r ** 5 * s ** 4 + 56953125 * p ** 10 * s ** 5 + 1381640625 * p ** 7 * q ** 2 * s ** 5 - 781250000 * p ** 4 * q ** 4 * s ** 5 + 878906250 * p * q ** 6 * s ** 5 - 2655703125 * p ** 8 * r * s ** 5 - 3223046875 * p ** 5 * q ** 2 * r * s ** 5 - 35117187500 * p ** 2 * q ** 4 * r * s ** 5 + 26573437500 * p ** 6 * r ** 2 * s ** 5 + 14785156250 * p ** 3 * q ** 2 * r ** 2 * s ** 5 - 52050781250 * q ** 4 * r ** 2 * s ** 5 - 103062500000 * p ** 4 * r ** 3 * s ** 5 - 281796875000 * p * q ** 2 * r ** 3 * s ** 5 + 146875000000 * p ** 2 * r ** 4 * s ** 5 - 37500000000 * r ** 5 * s ** 5 - 8789062500 * p ** 6 * q * s ** 6 - 3906250000 * p ** 3 * q ** 3 * s ** 6 + 1464843750 * q ** 5 * s ** 6 + 102929687500 * p ** 4 * q * r * s ** 6 + 297119140625 * p * q ** 3 * r * s ** 6 - 217773437500 * p ** 2 * q * r ** 2 * s ** 6 + 167968750000 * q * r ** 3 * s ** 6 + 10986328125 * p ** 5 * s ** 7 + 98876953125 * p ** 2 * q ** 2 * s ** 7 - 188964843750 * p ** 3 * r * s ** 7 - 278320312500 * q ** 2 * r * s ** 7 + 517578125000 * p * r ** 2 * s ** 7 - 610351562500 * p * q * s ** 8 + 762939453125 * s ** 9
        b[2][4] = -200 * p ** 7 * q ** 9 + 1850 * p ** 4 * q ** 11 + 21600 * p * q ** 13 + 3200 * p ** 8 * q ** 7 * r - 19200 * p ** 5 * q ** 9 * r - 316350 * p ** 2 * q ** 11 * r - 19050 * p ** 9 * q ** 5 * r ** 2 + 37400 * p ** 6 * q ** 7 * r ** 2 + 1759250 * p ** 3 * q ** 9 * r ** 2 + 440100 * q ** 11 * r ** 2 + 48750 * p ** 10 * q ** 3 * r ** 3 + 190200 * p ** 7 * q ** 5 * r ** 3 - 4604200 * p ** 4 * q ** 7 * r ** 3 - 6072800 * p * q ** 9 * r ** 3 - 43200 * p ** 11 * q * r ** 4 - 834500 * p ** 8 * q ** 3 * r ** 4 + 4916000 * p ** 5 * q ** 5 * r ** 4 + 27926850 * p ** 2 * q ** 7 * r ** 4 + 969600 * p ** 9 * q * r ** 5 + 2467200 * p ** 6 * q ** 3 * r ** 5 - 45393200 * p ** 3 * q ** 5 * r ** 5 - 5399500 * q ** 7 * r ** 5 - 7283200 * p ** 7 * q * r ** 6 + 10536000 * p ** 4 * q ** 3 * r ** 6 + 41656000 * p * q ** 5 * r ** 6 + 22784000 * p ** 5 * q * r ** 7 - 35200000 * p ** 2 * q ** 3 * r ** 7 - 25600000 * p ** 3 * q * r ** 8 + 96000000 * q ** 3 * r ** 8 - 3000 * p ** 9 * q ** 6 * s + 40400 * p ** 6 * q ** 8 * s + 136550 * p ** 3 * q ** 10 * s - 1647000 * q ** 12 * s + 40500 * p ** 10 * q ** 4 * r * s - 173600 * p ** 7 * q ** 6 * r * s - 126500 * p ** 4 * q ** 8 * r * s + 23969250 * p * q ** 10 * r * s - 153900 * p ** 11 * q ** 2 * r ** 2 * s - 486150 * p ** 8 * q ** 4 * r ** 2 * s - 4115800 * p ** 5 * q ** 6 * r ** 2 * s - 112653250 * p ** 2 * q ** 8 * r ** 2 * s + 129600 * p ** 12 * r ** 3 * s + 2683350 * p ** 9 * q ** 2 * r ** 3 * s + 10906650 * p ** 6 * q ** 4 * r ** 3 * s + 187289500 * p ** 3 * q ** 6 * r ** 3 * s + 44098750 * q ** 8 * r ** 3 * s - 4384800 * p ** 10 * r ** 4 * s - 35660800 * p ** 7 * q ** 2 * r ** 4 * s - 175420000 * p ** 4 * q ** 4 * r ** 4 * s - 426538750 * p * q ** 6 * r ** 4 * s + 60857600 * p ** 8 * r ** 5 * s + 349436000 * p ** 5 * q ** 2 * r ** 5 * s + 900600000 * p ** 2 * q ** 4 * r ** 5 * s - 429568000 * p ** 6 * r ** 6 * s - 1511200000 * p ** 3 * q ** 2 * r ** 6 * s - 1286000000 * q ** 4 * r ** 6 * s + 1472000000 * p ** 4 * r ** 7 * s + 1440000000 * p * q ** 2 * r ** 7 * s - 1920000000 * p ** 2 * r ** 8 * s - 36450 * p ** 11 * q ** 3 * s ** 2 - 188100 * p ** 8 * q ** 5 * s ** 2 - 5504750 * p ** 5 * q ** 7 * s ** 2 - 37968750 * p ** 2 * q ** 9 * s ** 2 + 255150 * p ** 12 * q * r * s ** 2 + 2754000 * p ** 9 * q ** 3 * r * s ** 2 + 49196500 * p ** 6 * q ** 5 * r * s ** 2 + 323587500 * p ** 3 * q ** 7 * r * s ** 2 - 83250000 * q ** 9 * r * s ** 2 - 465750 * p ** 10 * q * r ** 2 * s ** 2 - 31881500 * p ** 7 * q ** 3 * r ** 2 * s ** 2 - 415585000 * p ** 4 * q ** 5 * r ** 2 * s ** 2 + 1054775000 * p * q ** 7 * r ** 2 * s ** 2 - 96823500 * p ** 8 * q * r ** 3 * s ** 2 - 701490000 * p ** 5 * q ** 3 * r ** 3 * s ** 2 - 2953531250 * p ** 2 * q ** 5 * r ** 3 * s ** 2 + 1454560000 * p ** 6 * q * r ** 4 * s ** 2 + 7670500000 * p ** 3 * q ** 3 * r ** 4 * s ** 2 + 5661062500 * q ** 5 * r ** 4 * s ** 2 - 7785000000 * p ** 4 * q * r ** 5 * s ** 2 - 9450000000 * p * q ** 3 * r ** 5 * s ** 2 + 14000000000 * p ** 2 * q * r ** 6 * s ** 2 + 2400000000 * q * r ** 7 * s ** 2 - 437400 * p ** 13 * s ** 3 - 10145250 * p ** 10 * q ** 2 * s ** 3 - 121912500 * p ** 7 * q ** 4 * s ** 3 - 576531250 * p ** 4 * q ** 6 * s ** 3 - 528593750 * p * q ** 8 * s ** 3 + 12939750 * p ** 11 * r * s ** 3 + 313368750 * p ** 8 * q ** 2 * r * s ** 3 + 2171812500 * p ** 5 * q ** 4 * r * s ** 3 + 2381718750 * p ** 2 * q ** 6 * r * s ** 3 - 124638750 * p ** 9 * r ** 2 * s ** 3 - 3001575000 * p ** 6 * q ** 2 * r ** 2 * s ** 3 - 12259375000 * p ** 3 * q ** 4 * r ** 2 * s ** 3 - 9985312500 * q ** 6 * r ** 2 * s ** 3 + 384000000 * p ** 7 * r ** 3 * s ** 3 + 13997500000 * p ** 4 * q ** 2 * r ** 3 * s ** 3 + 20749531250 * p * q ** 4 * r ** 3 * s ** 3 - 553500000 * p ** 5 * r ** 4 * s ** 3 - 41835000000 * p ** 2 * q ** 2 * r ** 4 * s ** 3 + 5420000000 * p ** 3 * r ** 5 * s ** 3 - 16300000000 * q ** 2 * r ** 5 * s ** 3 - 17600000000 * p * r ** 6 * s ** 3 - 7593750 * p ** 9 * q * s ** 4 + 289218750 * p ** 6 * q ** 3 * s ** 4 + 3591406250 * p ** 3 * q ** 5 * s ** 4 + 5992187500 * q ** 7 * s ** 4 + 658125000 * p ** 7 * q * r * s ** 4 - 269531250 * p ** 4 * q ** 3 * r * s ** 4 - 15882812500 * p * q ** 5 * r * s ** 4 - 4785000000 * p ** 5 * q * r ** 2 * s ** 4 + 54375781250 * p ** 2 * q ** 3 * r ** 2 * s ** 4 - 5668750000 * p ** 3 * q * r ** 3 * s ** 4 + 35867187500 * q ** 3 * r ** 3 * s ** 4 + 113875000000 * p * q * r ** 4 * s ** 4 - 544218750 * p ** 8 * s ** 5 - 5407031250 * p ** 5 * q ** 2 * s ** 5 - 14277343750 * p ** 2 * q ** 4 * s ** 5 + 5421093750 * p ** 6 * r * s ** 5 - 24941406250 * p ** 3 * q ** 2 * r * s ** 5 - 25488281250 * q ** 4 * r * s ** 5 - 11500000000 * p ** 4 * r ** 2 * s ** 5 - 231894531250 * p * q ** 2 * r ** 2 * s ** 5 - 6250000000 * p ** 2 * r ** 3 * s ** 5 - 43750000000 * r ** 4 * s ** 5 + 35449218750 * p ** 4 * q * s ** 6 + 137695312500 * p * q ** 3 * s ** 6 + 34667968750 * p ** 2 * q * r * s ** 6 + 202148437500 * q * r ** 2 * s ** 6 - 33691406250 * p ** 3 * s ** 7 - 214843750000 * q ** 2 * s ** 7 - 31738281250 * p * r * s ** 7
        b[2][3] = -800 * p ** 5 * q ** 9 - 5400 * p ** 2 * q ** 11 + 5800 * p ** 6 * q ** 7 * r + 48750 * p ** 3 * q ** 9 * r + 16200 * q ** 11 * r - 3000 * p ** 7 * q ** 5 * r ** 2 - 108350 * p ** 4 * q ** 7 * r ** 2 - 263250 * p * q ** 9 * r ** 2 - 60700 * p ** 8 * q ** 3 * r ** 3 - 386250 * p ** 5 * q ** 5 * r ** 3 + 253100 * p ** 2 * q ** 7 * r ** 3 + 127800 * p ** 9 * q * r ** 4 + 2326700 * p ** 6 * q ** 3 * r ** 4 + 6565550 * p ** 3 * q ** 5 * r ** 4 - 705750 * q ** 7 * r ** 4 - 2903200 * p ** 7 * q * r ** 5 - 21218000 * p ** 4 * q ** 3 * r ** 5 + 1057000 * p * q ** 5 * r ** 5 + 20368000 * p ** 5 * q * r ** 6 + 33000000 * p ** 2 * q ** 3 * r ** 6 - 43200000 * p ** 3 * q * r ** 7 + 52000000 * q ** 3 * r ** 7 + 6200 * p ** 7 * q ** 6 * s + 188250 * p ** 4 * q ** 8 * s + 931500 * p * q ** 10 * s - 73800 * p ** 8 * q ** 4 * r * s - 1466850 * p ** 5 * q ** 6 * r * s - 6894000 * p ** 2 * q ** 8 * r * s + 315900 * p ** 9 * q ** 2 * r ** 2 * s + 4547000 * p ** 6 * q ** 4 * r ** 2 * s + 20362500 * p ** 3 * q ** 6 * r ** 2 * s + 15018750 * q ** 8 * r ** 2 * s - 653400 * p ** 10 * r ** 3 * s - 13897550 * p ** 7 * q ** 2 * r ** 3 * s - 76757500 * p ** 4 * q ** 4 * r ** 3 * s - 124207500 * p * q ** 6 * r ** 3 * s + 18567600 * p ** 8 * r ** 4 * s + 175911000 * p ** 5 * q ** 2 * r ** 4 * s + 253787500 * p ** 2 * q ** 4 * r ** 4 * s - 183816000 * p ** 6 * r ** 5 * s - 706900000 * p ** 3 * q ** 2 * r ** 5 * s - 665750000 * q ** 4 * r ** 5 * s + 740000000 * p ** 4 * r ** 6 * s + 890000000 * p * q ** 2 * r ** 6 * s - 1040000000 * p ** 2 * r ** 7 * s - 763000 * p ** 6 * q ** 5 * s ** 2 - 12375000 * p ** 3 * q ** 7 * s ** 2 - 40500000 * q ** 9 * s ** 2 + 364500 * p ** 10 * q * r * s ** 2 + 15537000 * p ** 7 * q ** 3 * r * s ** 2 + 154392500 * p ** 4 * q ** 5 * r * s ** 2 + 372206250 * p * q ** 7 * r * s ** 2 - 25481250 * p ** 8 * q * r ** 2 * s ** 2 - 386300000 * p ** 5 * q ** 3 * r ** 2 * s ** 2 - 996343750 * p ** 2 * q ** 5 * r ** 2 * s ** 2 + 459872500 * p ** 6 * q * r ** 3 * s ** 2 + 2943937500 * p ** 3 * q ** 3 * r ** 3 * s ** 2 + 2437781250 * q ** 5 * r ** 3 * s ** 2 - 2883750000 * p ** 4 * q * r ** 4 * s ** 2 - 4343750000 * p * q ** 3 * r ** 4 * s ** 2 + 5495000000 * p ** 2 * q * r ** 5 * s ** 2 + 1300000000 * q * r ** 6 * s ** 2 - 364500 * p ** 11 * s ** 3 - 13668750 * p ** 8 * q ** 2 * s ** 3 - 113406250 * p ** 5 * q ** 4 * s ** 3 - 159062500 * p ** 2 * q ** 6 * s ** 3 + 13972500 * p ** 9 * r * s ** 3 + 61537500 * p ** 6 * q ** 2 * r * s ** 3 - 1622656250 * p ** 3 * q ** 4 * r * s ** 3 - 2720625000 * q ** 6 * r * s ** 3 - 201656250 * p ** 7 * r ** 2 * s ** 3 + 1949687500 * p ** 4 * q ** 2 * r ** 2 * s ** 3 + 4979687500 * p * q ** 4 * r ** 2 * s ** 3 + 497125000 * p ** 5 * r ** 3 * s ** 3 - 11150625000 * p ** 2 * q ** 2 * r ** 3 * s ** 3 + 2982500000 * p ** 3 * r ** 4 * s ** 3 - 6612500000 * q ** 2 * r ** 4 * s ** 3 - 10450000000 * p * r ** 5 * s ** 3 + 126562500 * p ** 7 * q * s ** 4 + 1443750000 * p ** 4 * q ** 3 * s ** 4 + 281250000 * p * q ** 5 * s ** 4 - 1648125000 * p ** 5 * q * r * s ** 4 + 11271093750 * p ** 2 * q ** 3 * r * s ** 4 - 4785156250 * p ** 3 * q * r ** 2 * s ** 4 + 8808593750 * q ** 3 * r ** 2 * s ** 4 + 52390625000 * p * q * r ** 3 * s ** 4 - 611718750 * p ** 6 * s ** 5 - 13027343750 * p ** 3 * q ** 2 * s ** 5 - 1464843750 * q ** 4 * s ** 5 + 6492187500 * p ** 4 * r * s ** 5 - 65351562500 * p * q ** 2 * r * s ** 5 - 13476562500 * p ** 2 * r ** 2 * s ** 5 - 24218750000 * r ** 3 * s ** 5 + 41992187500 * p ** 2 * q * s ** 6 + 69824218750 * q * r * s ** 6 - 34179687500 * p * s ** 7
        b[2][2] = -1000 * p ** 6 * q ** 7 - 5150 * p ** 3 * q ** 9 + 10800 * q ** 11 + 11000 * p ** 7 * q ** 5 * r + 66450 * p ** 4 * q ** 7 * r - 127800 * p * q ** 9 * r - 41250 * p ** 8 * q ** 3 * r ** 2 - 368400 * p ** 5 * q ** 5 * r ** 2 + 204200 * p ** 2 * q ** 7 * r ** 2 + 54000 * p ** 9 * q * r ** 3 + 1040950 * p ** 6 * q ** 3 * r ** 3 + 2096500 * p ** 3 * q ** 5 * r ** 3 + 200000 * q ** 7 * r ** 3 - 1140000 * p ** 7 * q * r ** 4 - 7691000 * p ** 4 * q ** 3 * r ** 4 - 2281000 * p * q ** 5 * r ** 4 + 7296000 * p ** 5 * q * r ** 5 + 13300000 * p ** 2 * q ** 3 * r ** 5 - 14400000 * p ** 3 * q * r ** 6 + 14000000 * q ** 3 * r ** 6 - 9000 * p ** 8 * q ** 4 * s + 52100 * p ** 5 * q ** 6 * s + 710250 * p ** 2 * q ** 8 * s + 67500 * p ** 9 * q ** 2 * r * s - 256100 * p ** 6 * q ** 4 * r * s - 5753000 * p ** 3 * q ** 6 * r * s + 292500 * q ** 8 * r * s - 162000 * p ** 10 * r ** 2 * s - 1432350 * p ** 7 * q ** 2 * r ** 2 * s + 5410000 * p ** 4 * q ** 4 * r ** 2 * s - 7408750 * p * q ** 6 * r ** 2 * s + 4401000 * p ** 8 * r ** 3 * s + 24185000 * p ** 5 * q ** 2 * r ** 3 * s + 20781250 * p ** 2 * q ** 4 * r ** 3 * s - 43012000 * p ** 6 * r ** 4 * s - 146300000 * p ** 3 * q ** 2 * r ** 4 * s - 165875000 * q ** 4 * r ** 4 * s + 182000000 * p ** 4 * r ** 5 * s + 250000000 * p * q ** 2 * r ** 5 * s - 280000000 * p ** 2 * r ** 6 * s + 60750 * p ** 10 * q * s ** 2 + 2414250 * p ** 7 * q ** 3 * s ** 2 + 15770000 * p ** 4 * q ** 5 * s ** 2 + 15825000 * p * q ** 7 * s ** 2 - 6021000 * p ** 8 * q * r * s ** 2 - 62252500 * p ** 5 * q ** 3 * r * s ** 2 - 74718750 * p ** 2 * q ** 5 * r * s ** 2 + 90888750 * p ** 6 * q * r ** 2 * s ** 2 + 471312500 * p ** 3 * q ** 3 * r ** 2 * s ** 2 + 525875000 * q ** 5 * r ** 2 * s ** 2 - 539375000 * p ** 4 * q * r ** 3 * s ** 2 - 1030000000 * p * q ** 3 * r ** 3 * s ** 2 + 1142500000 * p ** 2 * q * r ** 4 * s ** 2 + 350000000 * q * r ** 5 * s ** 2 - 303750 * p ** 9 * s ** 3 - 35943750 * p ** 6 * q ** 2 * s ** 3 - 331875000 * p ** 3 * q ** 4 * s ** 3 - 505937500 * q ** 6 * s ** 3 + 8437500 * p ** 7 * r * s ** 3 + 530781250 * p ** 4 * q ** 2 * r * s ** 3 + 1150312500 * p * q ** 4 * r * s ** 3 - 154500000 * p ** 5 * r ** 2 * s ** 3 - 2059062500 * p ** 2 * q ** 2 * r ** 2 * s ** 3 + 1150000000 * p ** 3 * r ** 3 * s ** 3 - 1343750000 * q ** 2 * r ** 3 * s ** 3 - 2900000000 * p * r ** 4 * s ** 3 + 30937500 * p ** 5 * q * s ** 4 + 1166406250 * p ** 2 * q ** 3 * s ** 4 - 1496875000 * p ** 3 * q * r * s ** 4 + 1296875000 * q ** 3 * r * s ** 4 + 10640625000 * p * q * r ** 2 * s ** 4 - 281250000 * p ** 4 * s ** 5 - 9746093750 * p * q ** 2 * s ** 5 + 1269531250 * p ** 2 * r * s ** 5 - 7421875000 * r ** 2 * s ** 5 + 15625000000 * q * s ** 6
        b[2][1] = -1600 * p ** 4 * q ** 7 - 10800 * p * q ** 9 + 9800 * p ** 5 * q ** 5 * r + 80550 * p ** 2 * q ** 7 * r - 4600 * p ** 6 * q ** 3 * r ** 2 - 112700 * p ** 3 * q ** 5 * r ** 2 + 40500 * q ** 7 * r ** 2 - 34200 * p ** 7 * q * r ** 3 - 279500 * p ** 4 * q ** 3 * r ** 3 - 665750 * p * q ** 5 * r ** 3 + 632000 * p ** 5 * q * r ** 4 + 3200000 * p ** 2 * q ** 3 * r ** 4 - 2800000 * p ** 3 * q * r ** 5 + 3000000 * q ** 3 * r ** 5 - 18600 * p ** 6 * q ** 4 * s - 51750 * p ** 3 * q ** 6 * s + 405000 * q ** 8 * s + 21600 * p ** 7 * q ** 2 * r * s - 122500 * p ** 4 * q ** 4 * r * s - 2891250 * p * q ** 6 * r * s + 156600 * p ** 8 * r ** 2 * s + 1569750 * p ** 5 * q ** 2 * r ** 2 * s + 6943750 * p ** 2 * q ** 4 * r ** 2 * s - 3774000 * p ** 6 * r ** 3 * s - 27100000 * p ** 3 * q ** 2 * r ** 3 * s - 30187500 * q ** 4 * r ** 3 * s + 28000000 * p ** 4 * r ** 4 * s + 52500000 * p * q ** 2 * r ** 4 * s - 60000000 * p ** 2 * r ** 5 * s - 81000 * p ** 8 * q * s ** 2 - 240000 * p ** 5 * q ** 3 * s ** 2 + 937500 * p ** 2 * q ** 5 * s ** 2 + 3273750 * p ** 6 * q * r * s ** 2 + 30406250 * p ** 3 * q ** 3 * r * s ** 2 + 55687500 * q ** 5 * r * s ** 2 - 42187500 * p ** 4 * q * r ** 2 * s ** 2 - 112812500 * p * q ** 3 * r ** 2 * s ** 2 + 152500000 * p ** 2 * q * r ** 3 * s ** 2 + 75000000 * q * r ** 4 * s ** 2 - 4218750 * p ** 4 * q ** 2 * s ** 3 + 15156250 * p * q ** 4 * s ** 3 + 5906250 * p ** 5 * r * s ** 3 - 206562500 * p ** 2 * q ** 2 * r * s ** 3 + 107500000 * p ** 3 * r ** 2 * s ** 3 - 159375000 * q ** 2 * r ** 2 * s ** 3 - 612500000 * p * r ** 3 * s ** 3 + 135937500 * p ** 3 * q * s ** 4 + 46875000 * q ** 3 * s ** 4 + 1175781250 * p * q * r * s ** 4 - 292968750 * p ** 2 * s ** 5 - 1367187500 * r * s ** 5
        b[2][0] = -800 * p ** 5 * q ** 5 - 5400 * p ** 2 * q ** 7 + 6000 * p ** 6 * q ** 3 * r + 51700 * p ** 3 * q ** 5 * r + 27000 * q ** 7 * r - 10800 * p ** 7 * q * r ** 2 - 163250 * p ** 4 * q ** 3 * r ** 2 - 285750 * p * q ** 5 * r ** 2 + 192000 * p ** 5 * q * r ** 3 + 1000000 * p ** 2 * q ** 3 * r ** 3 - 800000 * p ** 3 * q * r ** 4 + 500000 * q ** 3 * r ** 4 - 10800 * p ** 7 * q ** 2 * s - 57500 * p ** 4 * q ** 4 * s + 67500 * p * q ** 6 * s + 32400 * p ** 8 * r * s + 279000 * p ** 5 * q ** 2 * r * s - 131250 * p ** 2 * q ** 4 * r * s - 729000 * p ** 6 * r ** 2 * s - 4100000 * p ** 3 * q ** 2 * r ** 2 * s - 5343750 * q ** 4 * r ** 2 * s + 5000000 * p ** 4 * r ** 3 * s + 10000000 * p * q ** 2 * r ** 3 * s - 10000000 * p ** 2 * r ** 4 * s + 641250 * p ** 6 * q * s ** 2 + 5812500 * p ** 3 * q ** 3 * s ** 2 + 10125000 * q ** 5 * s ** 2 - 7031250 * p ** 4 * q * r * s ** 2 - 20625000 * p * q ** 3 * r * s ** 2 + 17500000 * p ** 2 * q * r ** 2 * s ** 2 + 12500000 * q * r ** 3 * s ** 2 - 843750 * p ** 5 * s ** 3 - 19375000 * p ** 2 * q ** 2 * s ** 3 + 30000000 * p ** 3 * r * s ** 3 - 20312500 * q ** 2 * r * s ** 3 - 112500000 * p * r ** 2 * s ** 3 + 183593750 * p * q * s ** 4 - 292968750 * s ** 5
        b[3][5] = 500 * p ** 11 * q ** 6 + 9875 * p ** 8 * q ** 8 + 42625 * p ** 5 * q ** 10 - 35000 * p ** 2 * q ** 12 - 4500 * p ** 12 * q ** 4 * r - 108375 * p ** 9 * q ** 6 * r - 516750 * p ** 6 * q ** 8 * r + 1110500 * p ** 3 * q ** 10 * r + 2730000 * q ** 12 * r + 10125 * p ** 13 * q ** 2 * r ** 2 + 358250 * p ** 10 * q ** 4 * r ** 2 + 1908625 * p ** 7 * q ** 6 * r ** 2 - 11744250 * p ** 4 * q ** 8 * r ** 2 - 43383250 * p * q ** 10 * r ** 2 - 313875 * p ** 11 * q ** 2 * r ** 3 - 2074875 * p ** 8 * q ** 4 * r ** 3 + 52094750 * p ** 5 * q ** 6 * r ** 3 + 264567500 * p ** 2 * q ** 8 * r ** 3 + 796125 * p ** 9 * q ** 2 * r ** 4 - 92486250 * p ** 6 * q ** 4 * r ** 4 - 757957500 * p ** 3 * q ** 6 * r ** 4 - 29354375 * q ** 8 * r ** 4 + 60970000 * p ** 7 * q ** 2 * r ** 5 + 1112462500 * p ** 4 * q ** 4 * r ** 5 + 571094375 * p * q ** 6 * r ** 5 - 685290000 * p ** 5 * q ** 2 * r ** 6 - 2037800000 * p ** 2 * q ** 4 * r ** 6 + 2279600000 * p ** 3 * q ** 2 * r ** 7 + 849000000 * q ** 4 * r ** 7 - 1480000000 * p * q ** 2 * r ** 8 + 13500 * p ** 13 * q ** 3 * s + 363000 * p ** 10 * q ** 5 * s + 2861250 * p ** 7 * q ** 7 * s + 8493750 * p ** 4 * q ** 9 * s + 17031250 * p * q ** 11 * s - 60750 * p ** 14 * q * r * s - 2319750 * p ** 11 * q ** 3 * r * s - 22674250 * p ** 8 * q ** 5 * r * s - 74368750 * p ** 5 * q ** 7 * r * s - 170578125 * p ** 2 * q ** 9 * r * s + 2760750 * p ** 12 * q * r ** 2 * s + 46719000 * p ** 9 * q ** 3 * r ** 2 * s + 163356375 * p ** 6 * q ** 5 * r ** 2 * s + 360295625 * p ** 3 * q ** 7 * r ** 2 * s - 195990625 * q ** 9 * r ** 2 * s - 37341750 * p ** 10 * q * r ** 3 * s - 194739375 * p ** 7 * q ** 3 * r ** 3 * s - 105463125 * p ** 4 * q ** 5 * r ** 3 * s - 415825000 * p * q ** 7 * r ** 3 * s + 90180000 * p ** 8 * q * r ** 4 * s - 990552500 * p ** 5 * q ** 3 * r ** 4 * s + 3519212500 * p ** 2 * q ** 5 * r ** 4 * s + 1112220000 * p ** 6 * q * r ** 5 * s - 4508750000 * p ** 3 * q ** 3 * r ** 5 * s - 8159500000 * q ** 5 * r ** 5 * s - 4356000000 * p ** 4 * q * r ** 6 * s + 14615000000 * p * q ** 3 * r ** 6 * s - 2160000000 * p ** 2 * q * r ** 7 * s + 91125 * p ** 15 * s ** 2 + 3290625 * p ** 12 * q ** 2 * s ** 2 + 35100000 * p ** 9 * q ** 4 * s ** 2 + 175406250 * p ** 6 * q ** 6 * s ** 2 + 629062500 * p ** 3 * q ** 8 * s ** 2 + 910937500 * q ** 10 * s ** 2 - 5710500 * p ** 13 * r * s ** 2 - 100423125 * p ** 10 * q ** 2 * r * s ** 2 - 604743750 * p ** 7 * q ** 4 * r * s ** 2 - 2954843750 * p ** 4 * q ** 6 * r * s ** 2 - 4587578125 * p * q ** 8 * r * s ** 2 + 116194500 * p ** 11 * r ** 2 * s ** 2 + 1280716250 * p ** 8 * q ** 2 * r ** 2 * s ** 2 + 7401190625 * p ** 5 * q ** 4 * r ** 2 * s ** 2 + 11619937500 * p ** 2 * q ** 6 * r ** 2 * s ** 2 - 952173125 * p ** 9 * r ** 3 * s ** 2 - 6519712500 * p ** 6 * q ** 2 * r ** 3 * s ** 2 - 10238593750 * p ** 3 * q ** 4 * r ** 3 * s ** 2 + 29984609375 * q ** 6 * r ** 3 * s ** 2 + 2558300000 * p ** 7 * r ** 4 * s ** 2 + 16225000000 * p ** 4 * q ** 2 * r ** 4 * s ** 2 - 64994140625 * p * q ** 4 * r ** 4 * s ** 2 + 4202250000 * p ** 5 * r ** 5 * s ** 2 + 46925000000 * p ** 2 * q ** 2 * r ** 5 * s ** 2 - 28950000000 * p ** 3 * r ** 6 * s ** 2 - 1000000000 * q ** 2 * r ** 6 * s ** 2 + 37000000000 * p * r ** 7 * s ** 2 - 48093750 * p ** 11 * q * s ** 3 - 673359375 * p ** 8 * q ** 3 * s ** 3 - 2170312500 * p ** 5 * q ** 5 * s ** 3 - 2466796875 * p ** 2 * q ** 7 * s ** 3 + 647578125 * p ** 9 * q * r * s ** 3 + 597031250 * p ** 6 * q ** 3 * r * s ** 3 - 7542578125 * p ** 3 * q ** 5 * r * s ** 3 - 41125000000 * q ** 7 * r * s ** 3 - 2175828125 * p ** 7 * q * r ** 2 * s ** 3 - 7101562500 * p ** 4 * q ** 3 * r ** 2 * s ** 3 + 100596875000 * p * q ** 5 * r ** 2 * s ** 3 - 8984687500 * p ** 5 * q * r ** 3 * s ** 3 - 120070312500 * p ** 2 * q ** 3 * r ** 3 * s ** 3 + 57343750000 * p ** 3 * q * r ** 4 * s ** 3 + 9500000000 * q ** 3 * r ** 4 * s ** 3 - 342875000000 * p * q * r ** 5 * s ** 3 + 400781250 * p ** 10 * s ** 4 + 8531250000 * p ** 7 * q ** 2 * s ** 4 + 34033203125 * p ** 4 * q ** 4 * s ** 4 + 42724609375 * p * q ** 6 * s ** 4 - 6289453125 * p ** 8 * r * s ** 4 - 24037109375 * p ** 5 * q ** 2 * r * s ** 4 - 62626953125 * p ** 2 * q ** 4 * r * s ** 4 + 17299218750 * p ** 6 * r ** 2 * s ** 4 + 108357421875 * p ** 3 * q ** 2 * r ** 2 * s ** 4 - 55380859375 * q ** 4 * r ** 2 * s ** 4 + 105648437500 * p ** 4 * r ** 3 * s ** 4 + 1204228515625 * p * q ** 2 * r ** 3 * s ** 4 - 365000000000 * p ** 2 * r ** 4 * s ** 4 + 184375000000 * r ** 5 * s ** 4 - 32080078125 * p ** 6 * q * s ** 5 - 98144531250 * p ** 3 * q ** 3 * s ** 5 + 93994140625 * q ** 5 * s ** 5 - 178955078125 * p ** 4 * q * r * s ** 5 - 1299804687500 * p * q ** 3 * r * s ** 5 + 332421875000 * p ** 2 * q * r ** 2 * s ** 5 - 1195312500000 * q * r ** 3 * s ** 5 + 72021484375 * p ** 5 * s ** 6 + 323486328125 * p ** 2 * q ** 2 * s ** 6 + 682373046875 * p ** 3 * r * s ** 6 + 2447509765625 * q ** 2 * r * s ** 6 - 3011474609375 * p * r ** 2 * s ** 6 + 3051757812500 * p * q * s ** 7 - 7629394531250 * s ** 8
        b[3][4] = 1500 * p ** 9 * q ** 6 + 69625 * p ** 6 * q ** 8 + 590375 * p ** 3 * q ** 10 + 1035000 * q ** 12 - 13500 * p ** 10 * q ** 4 * r - 760625 * p ** 7 * q ** 6 * r - 7904500 * p ** 4 * q ** 8 * r - 18169250 * p * q ** 10 * r + 30375 * p ** 11 * q ** 2 * r ** 2 + 2628625 * p ** 8 * q ** 4 * r ** 2 + 37879000 * p ** 5 * q ** 6 * r ** 2 + 121367500 * p ** 2 * q ** 8 * r ** 2 - 2699250 * p ** 9 * q ** 2 * r ** 3 - 76776875 * p ** 6 * q ** 4 * r ** 3 - 403583125 * p ** 3 * q ** 6 * r ** 3 - 78865625 * q ** 8 * r ** 3 + 60907500 * p ** 7 * q ** 2 * r ** 4 + 735291250 * p ** 4 * q ** 4 * r ** 4 + 781142500 * p * q ** 6 * r ** 4 - 558270000 * p ** 5 * q ** 2 * r ** 5 - 2150725000 * p ** 2 * q ** 4 * r ** 5 + 2015400000 * p ** 3 * q ** 2 * r ** 6 + 1181000000 * q ** 4 * r ** 6 - 2220000000 * p * q ** 2 * r ** 7 + 40500 * p ** 11 * q ** 3 * s + 1376500 * p ** 8 * q ** 5 * s + 9953125 * p ** 5 * q ** 7 * s + 9765625 * p ** 2 * q ** 9 * s - 182250 * p ** 12 * q * r * s - 8859000 * p ** 9 * q ** 3 * r * s - 82854500 * p ** 6 * q ** 5 * r * s - 71511250 * p ** 3 * q ** 7 * r * s + 273631250 * q ** 9 * r * s + 10233000 * p ** 10 * q * r ** 2 * s + 179627500 * p ** 7 * q ** 3 * r ** 2 * s + 25164375 * p ** 4 * q ** 5 * r ** 2 * s - 2927290625 * p * q ** 7 * r ** 2 * s - 171305000 * p ** 8 * q * r ** 3 * s - 544768750 * p ** 5 * q ** 3 * r ** 3 * s + 7583437500 * p ** 2 * q ** 5 * r ** 3 * s + 1139860000 * p ** 6 * q * r ** 4 * s - 6489375000 * p ** 3 * q ** 3 * r ** 4 * s - 9625375000 * q ** 5 * r ** 4 * s - 1838000000 * p ** 4 * q * r ** 5 * s + 19835000000 * p * q ** 3 * r ** 5 * s - 3240000000 * p ** 2 * q * r ** 6 * s + 273375 * p ** 13 * s ** 2 + 9753750 * p ** 10 * q ** 2 * s ** 2 + 82575000 * p ** 7 * q ** 4 * s ** 2 + 202265625 * p ** 4 * q ** 6 * s ** 2 + 556093750 * p * q ** 8 * s ** 2 - 11552625 * p ** 11 * r * s ** 2 - 115813125 * p ** 8 * q ** 2 * r * s ** 2 + 630590625 * p ** 5 * q ** 4 * r * s ** 2 + 1347015625 * p ** 2 * q ** 6 * r * s ** 2 + 157578750 * p ** 9 * r ** 2 * s ** 2 - 689206250 * p ** 6 * q ** 2 * r ** 2 * s ** 2 - 4299609375 * p ** 3 * q ** 4 * r ** 2 * s ** 2 + 23896171875 * q ** 6 * r ** 2 * s ** 2 - 1022437500 * p ** 7 * r ** 3 * s ** 2 + 6648125000 * p ** 4 * q ** 2 * r ** 3 * s ** 2 - 52895312500 * p * q ** 4 * r ** 3 * s ** 2 + 4401750000 * p ** 5 * r ** 4 * s ** 2 + 26500000000 * p ** 2 * q ** 2 * r ** 4 * s ** 2 - 22125000000 * p ** 3 * r ** 5 * s ** 2 - 1500000000 * q ** 2 * r ** 5 * s ** 2 + 55500000000 * p * r ** 6 * s ** 2 - 137109375 * p ** 9 * q * s ** 3 - 1955937500 * p ** 6 * q ** 3 * s ** 3 - 6790234375 * p ** 3 * q ** 5 * s ** 3 - 16996093750 * q ** 7 * s ** 3 + 2146218750 * p ** 7 * q * r * s ** 3 + 6570312500 * p ** 4 * q ** 3 * r * s ** 3 + 39918750000 * p * q ** 5 * r * s ** 3 - 7673281250 * p ** 5 * q * r ** 2 * s ** 3 - 52000000000 * p ** 2 * q ** 3 * r ** 2 * s ** 3 + 50796875000 * p ** 3 * q * r ** 3 * s ** 3 + 18750000000 * q ** 3 * r ** 3 * s ** 3 - 399875000000 * p * q * r ** 4 * s ** 3 + 780468750 * p ** 8 * s ** 4 + 14455078125 * p ** 5 * q ** 2 * s ** 4 + 10048828125 * p ** 2 * q ** 4 * s ** 4 - 15113671875 * p ** 6 * r * s ** 4 + 39298828125 * p ** 3 * q ** 2 * r * s ** 4 - 52138671875 * q ** 4 * r * s ** 4 + 45964843750 * p ** 4 * r ** 2 * s ** 4 + 914414062500 * p * q ** 2 * r ** 2 * s ** 4 + 1953125000 * p ** 2 * r ** 3 * s ** 4 + 334375000000 * r ** 4 * s ** 4 - 149169921875 * p ** 4 * q * s ** 5 - 459716796875 * p * q ** 3 * s ** 5 - 325585937500 * p ** 2 * q * r * s ** 5 - 1462890625000 * q * r ** 2 * s ** 5 + 296630859375 * p ** 3 * s ** 6 + 1324462890625 * q ** 2 * s ** 6 + 307617187500 * p * r * s ** 6
        b[3][3] = -20750 * p ** 7 * q ** 6 - 290125 * p ** 4 * q ** 8 - 993000 * p * q ** 10 + 146125 * p ** 8 * q ** 4 * r + 2721500 * p ** 5 * q ** 6 * r + 11833750 * p ** 2 * q ** 8 * r - 237375 * p ** 9 * q ** 2 * r ** 2 - 8167500 * p ** 6 * q ** 4 * r ** 2 - 54605625 * p ** 3 * q ** 6 * r ** 2 - 23802500 * q ** 8 * r ** 2 + 8927500 * p ** 7 * q ** 2 * r ** 3 + 131184375 * p ** 4 * q ** 4 * r ** 3 + 254695000 * p * q ** 6 * r ** 3 - 121561250 * p ** 5 * q ** 2 * r ** 4 - 728003125 * p ** 2 * q ** 4 * r ** 4 + 702550000 * p ** 3 * q ** 2 * r ** 5 + 597312500 * q ** 4 * r ** 5 - 1202500000 * p * q ** 2 * r ** 6 - 194625 * p ** 9 * q ** 3 * s - 1568875 * p ** 6 * q ** 5 * s + 9685625 * p ** 3 * q ** 7 * s + 74662500 * q ** 9 * s + 327375 * p ** 10 * q * r * s + 1280000 * p ** 7 * q ** 3 * r * s - 123703750 * p ** 4 * q ** 5 * r * s - 850121875 * p * q ** 7 * r * s - 7436250 * p ** 8 * q * r ** 2 * s + 164820000 * p ** 5 * q ** 3 * r ** 2 * s + 2336659375 * p ** 2 * q ** 5 * r ** 2 * s + 32202500 * p ** 6 * q * r ** 3 * s - 2429765625 * p ** 3 * q ** 3 * r ** 3 * s - 4318609375 * q ** 5 * r ** 3 * s + 148000000 * p ** 4 * q * r ** 4 * s + 9902812500 * p * q ** 3 * r ** 4 * s - 1755000000 * p ** 2 * q * r ** 5 * s + 1154250 * p ** 11 * s ** 2 + 36821250 * p ** 8 * q ** 2 * s ** 2 + 372825000 * p ** 5 * q ** 4 * s ** 2 + 1170921875 * p ** 2 * q ** 6 * s ** 2 - 38913750 * p ** 9 * r * s ** 2 - 797071875 * p ** 6 * q ** 2 * r * s ** 2 - 2848984375 * p ** 3 * q ** 4 * r * s ** 2 + 7651406250 * q ** 6 * r * s ** 2 + 415068750 * p ** 7 * r ** 2 * s ** 2 + 3151328125 * p ** 4 * q ** 2 * r ** 2 * s ** 2 - 17696875000 * p * q ** 4 * r ** 2 * s ** 2 - 725968750 * p ** 5 * r ** 3 * s ** 2 + 5295312500 * p ** 2 * q ** 2 * r ** 3 * s ** 2 - 8581250000 * p ** 3 * r ** 4 * s ** 2 - 812500000 * q ** 2 * r ** 4 * s ** 2 + 30062500000 * p * r ** 5 * s ** 2 - 110109375 * p ** 7 * q * s ** 3 - 1976562500 * p ** 4 * q ** 3 * s ** 3 - 6329296875 * p * q ** 5 * s ** 3 + 2256328125 * p ** 5 * q * r * s ** 3 + 8554687500 * p ** 2 * q ** 3 * r * s ** 3 + 12947265625 * p ** 3 * q * r ** 2 * s ** 3 + 7984375000 * q ** 3 * r ** 2 * s ** 3 - 167039062500 * p * q * r ** 3 * s ** 3 + 1181250000 * p ** 6 * s ** 4 + 17873046875 * p ** 3 * q ** 2 * s ** 4 - 20449218750 * q ** 4 * s ** 4 - 16265625000 * p ** 4 * r * s ** 4 + 260869140625 * p * q ** 2 * r * s ** 4 + 21025390625 * p ** 2 * r ** 2 * s ** 4 + 207617187500 * r ** 3 * s ** 4 - 207177734375 * p ** 2 * q * s ** 5 - 615478515625 * q * r * s ** 5 + 301513671875 * p * s ** 6
        b[3][2] = 53125 * p ** 5 * q ** 6 + 425000 * p ** 2 * q ** 8 - 394375 * p ** 6 * q ** 4 * r - 4301875 * p ** 3 * q ** 6 * r - 3225000 * q ** 8 * r + 851250 * p ** 7 * q ** 2 * r ** 2 + 16910625 * p ** 4 * q ** 4 * r ** 2 + 44210000 * p * q ** 6 * r ** 2 - 20474375 * p ** 5 * q ** 2 * r ** 3 - 147190625 * p ** 2 * q ** 4 * r ** 3 + 163975000 * p ** 3 * q ** 2 * r ** 4 + 156812500 * q ** 4 * r ** 4 - 323750000 * p * q ** 2 * r ** 5 - 99375 * p ** 7 * q ** 3 * s - 6395000 * p ** 4 * q ** 5 * s - 49243750 * p * q ** 7 * s - 1164375 * p ** 8 * q * r * s + 4465625 * p ** 5 * q ** 3 * r * s + 205546875 * p ** 2 * q ** 5 * r * s + 12163750 * p ** 6 * q * r ** 2 * s - 315546875 * p ** 3 * q ** 3 * r ** 2 * s - 946453125 * q ** 5 * r ** 2 * s - 23500000 * p ** 4 * q * r ** 3 * s + 2313437500 * p * q ** 3 * r ** 3 * s - 472500000 * p ** 2 * q * r ** 4 * s + 1316250 * p ** 9 * s ** 2 + 22715625 * p ** 6 * q ** 2 * s ** 2 + 206953125 * p ** 3 * q ** 4 * s ** 2 + 1220000000 * q ** 6 * s ** 2 - 20953125 * p ** 7 * r * s ** 2 - 277656250 * p ** 4 * q ** 2 * r * s ** 2 - 3317187500 * p * q ** 4 * r * s ** 2 + 293734375 * p ** 5 * r ** 2 * s ** 2 + 1351562500 * p ** 2 * q ** 2 * r ** 2 * s ** 2 - 2278125000 * p ** 3 * r ** 3 * s ** 2 - 218750000 * q ** 2 * r ** 3 * s ** 2 + 8093750000 * p * r ** 4 * s ** 2 - 9609375 * p ** 5 * q * s ** 3 + 240234375 * p ** 2 * q ** 3 * s ** 3 + 2310546875 * p ** 3 * q * r * s ** 3 + 1171875000 * q ** 3 * r * s ** 3 - 33460937500 * p * q * r ** 2 * s ** 3 + 2185546875 * p ** 4 * s ** 4 + 32578125000 * p * q ** 2 * s ** 4 - 8544921875 * p ** 2 * r * s ** 4 + 58398437500 * r ** 2 * s ** 4 - 114013671875 * q * s ** 5
        b[3][1] = -16250 * p ** 6 * q ** 4 - 191875 * p ** 3 * q ** 6 - 495000 * q ** 8 + 73125 * p ** 7 * q ** 2 * r + 1437500 * p ** 4 * q ** 4 * r + 5866250 * p * q ** 6 * r - 2043125 * p ** 5 * q ** 2 * r ** 2 - 17218750 * p ** 2 * q ** 4 * r ** 2 + 19106250 * p ** 3 * q ** 2 * r ** 3 + 34015625 * q ** 4 * r ** 3 - 69375000 * p * q ** 2 * r ** 4 - 219375 * p ** 8 * q * s - 2846250 * p ** 5 * q ** 3 * s - 8021875 * p ** 2 * q ** 5 * s + 3420000 * p ** 6 * q * r * s - 1640625 * p ** 3 * q ** 3 * r * s - 152468750 * q ** 5 * r * s + 3062500 * p ** 4 * q * r ** 2 * s + 381171875 * p * q ** 3 * r ** 2 * s - 101250000 * p ** 2 * q * r ** 3 * s + 2784375 * p ** 7 * s ** 2 + 43515625 * p ** 4 * q ** 2 * s ** 2 + 115625000 * p * q ** 4 * s ** 2 - 48140625 * p ** 5 * r * s ** 2 - 307421875 * p ** 2 * q ** 2 * r * s ** 2 - 25781250 * p ** 3 * r ** 2 * s ** 2 - 46875000 * q ** 2 * r ** 2 * s ** 2 + 1734375000 * p * r ** 3 * s ** 2 - 128906250 * p ** 3 * q * s ** 3 + 339843750 * q ** 3 * s ** 3 - 4583984375 * p * q * r * s ** 3 + 2236328125 * p ** 2 * s ** 4 + 12255859375 * r * s ** 4
        b[3][0] = 31875 * p ** 4 * q ** 4 + 255000 * p * q ** 6 - 82500 * p ** 5 * q ** 2 * r - 1106250 * p ** 2 * q ** 4 * r + 1653125 * p ** 3 * q ** 2 * r ** 2 + 5187500 * q ** 4 * r ** 2 - 11562500 * p * q ** 2 * r ** 3 - 118125 * p ** 6 * q * s - 3593750 * p ** 3 * q ** 3 * s - 23812500 * q ** 5 * s + 4656250 * p ** 4 * q * r * s + 67109375 * p * q ** 3 * r * s - 16875000 * p ** 2 * q * r ** 2 * s - 984375 * p ** 5 * s ** 2 - 19531250 * p ** 2 * q ** 2 * s ** 2 - 37890625 * p ** 3 * r * s ** 2 - 7812500 * q ** 2 * r * s ** 2 + 289062500 * p * r ** 2 * s ** 2 - 529296875 * p * q * s ** 3 + 2343750000 * s ** 4
        b[4][5] = 600 * p ** 10 * q ** 10 + 13850 * p ** 7 * q ** 12 + 106150 * p ** 4 * q ** 14 + 270000 * p * q ** 16 - 9300 * p ** 11 * q ** 8 * r - 234075 * p ** 8 * q ** 10 * r - 1942825 * p ** 5 * q ** 12 * r - 5319900 * p ** 2 * q ** 14 * r + 52050 * p ** 12 * q ** 6 * r ** 2 + 1481025 * p ** 9 * q ** 8 * r ** 2 + 13594450 * p ** 6 * q ** 10 * r ** 2 + 40062750 * p ** 3 * q ** 12 * r ** 2 - 3569400 * q ** 14 * r ** 2 - 122175 * p ** 13 * q ** 4 * r ** 3 - 4260350 * p ** 10 * q ** 6 * r ** 3 - 45052375 * p ** 7 * q ** 8 * r ** 3 - 142634900 * p ** 4 * q ** 10 * r ** 3 + 54186350 * p * q ** 12 * r ** 3 + 97200 * p ** 14 * q ** 2 * r ** 4 + 5284225 * p ** 11 * q ** 4 * r ** 4 + 70389525 * p ** 8 * q ** 6 * r ** 4 + 232732850 * p ** 5 * q ** 8 * r ** 4 - 318849400 * p ** 2 * q ** 10 * r ** 4 - 2046000 * p ** 12 * q ** 2 * r ** 5 - 43874125 * p ** 9 * q ** 4 * r ** 5 - 107411850 * p ** 6 * q ** 6 * r ** 5 + 948310700 * p ** 3 * q ** 8 * r ** 5 - 34763575 * q ** 10 * r ** 5 + 5915600 * p ** 10 * q ** 2 * r ** 6 - 115887800 * p ** 7 * q ** 4 * r ** 6 - 1649542400 * p ** 4 * q ** 6 * r ** 6 + 224468875 * p * q ** 8 * r ** 6 + 120252800 * p ** 8 * q ** 2 * r ** 7 + 1779902000 * p ** 5 * q ** 4 * r ** 7 - 288250000 * p ** 2 * q ** 6 * r ** 7 - 915200000 * p ** 6 * q ** 2 * r ** 8 - 1164000000 * p ** 3 * q ** 4 * r ** 8 - 444200000 * q ** 6 * r ** 8 + 2502400000 * p ** 4 * q ** 2 * r ** 9 + 1984000000 * p * q ** 4 * r ** 9 - 2880000000 * p ** 2 * q ** 2 * r ** 10 + 20700 * p ** 12 * q ** 7 * s + 551475 * p ** 9 * q ** 9 * s + 5194875 * p ** 6 * q ** 11 * s + 18985000 * p ** 3 * q ** 13 * s + 16875000 * q ** 15 * s - 218700 * p ** 13 * q ** 5 * r * s - 6606475 * p ** 10 * q ** 7 * r * s - 69770850 * p ** 7 * q ** 9 * r * s - 285325500 * p ** 4 * q ** 11 * r * s - 292005000 * p * q ** 13 * r * s + 694575 * p ** 14 * q ** 3 * r ** 2 * s + 26187750 * p ** 11 * q ** 5 * r ** 2 * s + 328992825 * p ** 8 * q ** 7 * r ** 2 * s + 1573292400 * p ** 5 * q ** 9 * r ** 2 * s + 1930043875 * p ** 2 * q ** 11 * r ** 2 * s - 583200 * p ** 15 * q * r ** 3 * s - 37263225 * p ** 12 * q ** 3 * r ** 3 * s - 638579425 * p ** 9 * q ** 5 * r ** 3 * s - 3920212225 * p ** 6 * q ** 7 * r ** 3 * s - 6327336875 * p ** 3 * q ** 9 * r ** 3 * s + 440969375 * q ** 11 * r ** 3 * s + 13446000 * p ** 13 * q * r ** 4 * s + 462330325 * p ** 10 * q ** 3 * r ** 4 * s + 4509088275 * p ** 7 * q ** 5 * r ** 4 * s + 11709795625 * p ** 4 * q ** 7 * r ** 4 * s - 3579565625 * p * q ** 9 * r ** 4 * s - 85033600 * p ** 11 * q * r ** 5 * s - 2136801600 * p ** 8 * q ** 3 * r ** 5 * s - 12221575800 * p ** 5 * q ** 5 * r ** 5 * s + 9431044375 * p ** 2 * q ** 7 * r ** 5 * s + 10643200 * p ** 9 * q * r ** 6 * s + 4565594000 * p ** 6 * q ** 3 * r ** 6 * s - 1778590000 * p ** 3 * q ** 5 * r ** 6 * s + 4842175000 * q ** 7 * r ** 6 * s + 712320000 * p ** 7 * q * r ** 7 * s - 16182000000 * p ** 4 * q ** 3 * r ** 7 * s - 21918000000 * p * q ** 5 * r ** 7 * s - 742400000 * p ** 5 * q * r ** 8 * s + 31040000000 * p ** 2 * q ** 3 * r ** 8 * s + 1280000000 * p ** 3 * q * r ** 9 * s + 4800000000 * q ** 3 * r ** 9 * s + 230850 * p ** 14 * q ** 4 * s ** 2 + 7373250 * p ** 11 * q ** 6 * s ** 2 + 85045625 * p ** 8 * q ** 8 * s ** 2 + 399140625 * p ** 5 * q ** 10 * s ** 2 + 565031250 * p ** 2 * q ** 12 * s ** 2 - 1257525 * p ** 15 * q ** 2 * r * s ** 2 - 52728975 * p ** 12 * q ** 4 * r * s ** 2 - 743466375 * p ** 9 * q ** 6 * r * s ** 2 - 4144915000 * p ** 6 * q ** 8 * r * s ** 2 - 7102690625 * p ** 3 * q ** 10 * r * s ** 2 - 1389937500 * q ** 12 * r * s ** 2 + 874800 * p ** 16 * r ** 2 * s ** 2 + 89851275 * p ** 13 * q ** 2 * r ** 2 * s ** 2 + 1897236775 * p ** 10 * q ** 4 * r ** 2 * s ** 2 + 14144163000 * p ** 7 * q ** 6 * r ** 2 * s ** 2 + 31942921875 * p ** 4 * q ** 8 * r ** 2 * s ** 2 + 13305118750 * p * q ** 10 * r ** 2 * s ** 2 - 23004000 * p ** 14 * r ** 3 * s ** 2 - 1450715475 * p ** 11 * q ** 2 * r ** 3 * s ** 2 - 19427105000 * p ** 8 * q ** 4 * r ** 3 * s ** 2 - 70634028750 * p ** 5 * q ** 6 * r ** 3 * s ** 2 - 47854218750 * p ** 2 * q ** 8 * r ** 3 * s ** 2 + 204710400 * p ** 12 * r ** 4 * s ** 2 + 10875135000 * p ** 9 * q ** 2 * r ** 4 * s ** 2 + 83618806250 * p ** 6 * q ** 4 * r ** 4 * s ** 2 + 62744500000 * p ** 3 * q ** 6 * r ** 4 * s ** 2 - 19806718750 * q ** 8 * r ** 4 * s ** 2 - 757094800 * p ** 10 * r ** 5 * s ** 2 - 37718030000 * p ** 7 * q ** 2 * r ** 5 * s ** 2 - 22479500000 * p ** 4 * q ** 4 * r ** 5 * s ** 2 + 91556093750 * p * q ** 6 * r ** 5 * s ** 2 + 2306320000 * p ** 8 * r ** 6 * s ** 2 + 55539600000 * p ** 5 * q ** 2 * r ** 6 * s ** 2 - 112851250000 * p ** 2 * q ** 4 * r ** 6 * s ** 2 - 10720000000 * p ** 6 * r ** 7 * s ** 2 - 64720000000 * p ** 3 * q ** 2 * r ** 7 * s ** 2 - 59925000000 * q ** 4 * r ** 7 * s ** 2 + 28000000000 * p ** 4 * r ** 8 * s ** 2 + 28000000000 * p * q ** 2 * r ** 8 * s ** 2 - 24000000000 * p ** 2 * r ** 9 * s ** 2 + 820125 * p ** 16 * q * s ** 3 + 36804375 * p ** 13 * q ** 3 * s ** 3 + 552225000 * p ** 10 * q ** 5 * s ** 3 + 3357593750 * p ** 7 * q ** 7 * s ** 3 + 7146562500 * p ** 4 * q ** 9 * s ** 3 + 3851562500 * p * q ** 11 * s ** 3 - 92400750 * p ** 14 * q * r * s ** 3 - 2350175625 * p ** 11 * q ** 3 * r * s ** 3 - 19470640625 * p ** 8 * q ** 5 * r * s ** 3 - 52820593750 * p ** 5 * q ** 7 * r * s ** 3 - 45447734375 * p ** 2 * q ** 9 * r * s ** 3 + 1824363000 * p ** 12 * q * r ** 2 * s ** 3 + 31435234375 * p ** 9 * q ** 3 * r ** 2 * s ** 3 + 141717537500 * p ** 6 * q ** 5 * r ** 2 * s ** 3 + 228370781250 * p ** 3 * q ** 7 * r ** 2 * s ** 3 + 34610078125 * q ** 9 * r ** 2 * s ** 3 - 17591825625 * p ** 10 * q * r ** 3 * s ** 3 - 188927187500 * p ** 7 * q ** 3 * r ** 3 * s ** 3 - 502088984375 * p ** 4 * q ** 5 * r ** 3 * s ** 3 - 187849296875 * p * q ** 7 * r ** 3 * s ** 3 + 75577750000 * p ** 8 * q * r ** 4 * s ** 3 + 342800000000 * p ** 5 * q ** 3 * r ** 4 * s ** 3 + 295384296875 * p ** 2 * q ** 5 * r ** 4 * s ** 3 - 107681250000 * p ** 6 * q * r ** 5 * s ** 3 + 53330000000 * p ** 3 * q ** 3 * r ** 5 * s ** 3 + 271586875000 * q ** 5 * r ** 5 * s ** 3 - 26410000000 * p ** 4 * q * r ** 6 * s ** 3 - 188200000000 * p * q ** 3 * r ** 6 * s ** 3 + 92000000000 * p ** 2 * q * r ** 7 * s ** 3 + 120000000000 * q * r ** 8 * s ** 3 + 47840625 * p ** 15 * s ** 4 + 1150453125 * p ** 12 * q ** 2 * s ** 4 + 9229453125 * p ** 9 * q ** 4 * s ** 4 + 24954687500 * p ** 6 * q ** 6 * s ** 4 + 22978515625 * p ** 3 * q ** 8 * s ** 4 + 1367187500 * q ** 10 * s ** 4 - 1193737500 * p ** 13 * r * s ** 4 - 20817843750 * p ** 10 * q ** 2 * r * s ** 4 - 98640000000 * p ** 7 * q ** 4 * r * s ** 4 - 225767187500 * p ** 4 * q ** 6 * r * s ** 4 - 74707031250 * p * q ** 8 * r * s ** 4 + 13431318750 * p ** 11 * r ** 2 * s ** 4 + 188709843750 * p ** 8 * q ** 2 * r ** 2 * s ** 4 + 875157656250 * p ** 5 * q ** 4 * r ** 2 * s ** 4 + 593812890625 * p ** 2 * q ** 6 * r ** 2 * s ** 4 - 69869296875 * p ** 9 * r ** 3 * s ** 4 - 854811093750 * p ** 6 * q ** 2 * r ** 3 * s ** 4 - 1730658203125 * p ** 3 * q ** 4 * r ** 3 * s ** 4 - 570867187500 * q ** 6 * r ** 3 * s ** 4 + 162075625000 * p ** 7 * r ** 4 * s ** 4 + 1536375000000 * p ** 4 * q ** 2 * r ** 4 * s ** 4 + 765156250000 * p * q ** 4 * r ** 4 * s ** 4 - 165988750000 * p ** 5 * r ** 5 * s ** 4 - 728968750000 * p ** 2 * q ** 2 * r ** 5 * s ** 4 + 121500000000 * p ** 3 * r ** 6 * s ** 4 - 1039375000000 * q ** 2 * r ** 6 * s ** 4 - 100000000000 * p * r ** 7 * s ** 4 - 379687500 * p ** 11 * q * s ** 5 - 11607421875 * p ** 8 * q ** 3 * s ** 5 - 20830078125 * p ** 5 * q ** 5 * s ** 5 - 33691406250 * p ** 2 * q ** 7 * s ** 5 - 41491406250 * p ** 9 * q * r * s ** 5 - 419054687500 * p ** 6 * q ** 3 * r * s ** 5 - 129511718750 * p ** 3 * q ** 5 * r * s ** 5 + 311767578125 * q ** 7 * r * s ** 5 + 620116015625 * p ** 7 * q * r ** 2 * s ** 5 + 1154687500000 * p ** 4 * q ** 3 * r ** 2 * s ** 5 + 36455078125 * p * q ** 5 * r ** 2 * s ** 5 - 2265953125000 * p ** 5 * q * r ** 3 * s ** 5 - 1509521484375 * p ** 2 * q ** 3 * r ** 3 * s ** 5 + 2530468750000 * p ** 3 * q * r ** 4 * s ** 5 + 3259765625000 * q ** 3 * r ** 4 * s ** 5 + 93750000000 * p * q * r ** 5 * s ** 5 + 23730468750 * p ** 10 * s ** 6 + 243603515625 * p ** 7 * q ** 2 * s ** 6 + 341552734375 * p ** 4 * q ** 4 * s ** 6 - 12207031250 * p * q ** 6 * s ** 6 - 357099609375 * p ** 8 * r * s ** 6 - 298193359375 * p ** 5 * q ** 2 * r * s ** 6 + 406738281250 * p ** 2 * q ** 4 * r * s ** 6 + 1615683593750 * p ** 6 * r ** 2 * s ** 6 + 558593750000 * p ** 3 * q ** 2 * r ** 2 * s ** 6 - 2811035156250 * q ** 4 * r ** 2 * s ** 6 - 2960937500000 * p ** 4 * r ** 3 * s ** 6 - 3802246093750 * p * q ** 2 * r ** 3 * s ** 6 + 2347656250000 * p ** 2 * r ** 4 * s ** 6 - 671875000000 * r ** 5 * s ** 6 - 651855468750 * p ** 6 * q * s ** 7 - 1458740234375 * p ** 3 * q ** 3 * s ** 7 - 152587890625 * q ** 5 * s ** 7 + 1628417968750 * p ** 4 * q * r * s ** 7 + 3948974609375 * p * q ** 3 * r * s ** 7 - 916748046875 * p ** 2 * q * r ** 2 * s ** 7 + 1611328125000 * q * r ** 3 * s ** 7 + 640869140625 * p ** 5 * s ** 8 + 1068115234375 * p ** 2 * q ** 2 * s ** 8 - 2044677734375 * p ** 3 * r * s ** 8 - 3204345703125 * q ** 2 * r * s ** 8 + 1739501953125 * p * r ** 2 * s ** 8
        b[4][4] = -600 * p ** 11 * q ** 8 - 14050 * p ** 8 * q ** 10 - 109100 * p ** 5 * q ** 12 - 280800 * p ** 2 * q ** 14 + 7200 * p ** 12 * q ** 6 * r + 188700 * p ** 9 * q ** 8 * r + 1621725 * p ** 6 * q ** 10 * r + 4577075 * p ** 3 * q ** 12 * r + 5400 * q ** 14 * r - 28350 * p ** 13 * q ** 4 * r ** 2 - 910600 * p ** 10 * q ** 6 * r ** 2 - 9237975 * p ** 7 * q ** 8 * r ** 2 - 30718900 * p ** 4 * q ** 10 * r ** 2 - 5575950 * p * q ** 12 * r ** 2 + 36450 * p ** 14 * q ** 2 * r ** 3 + 1848125 * p ** 11 * q ** 4 * r ** 3 + 25137775 * p ** 8 * q ** 6 * r ** 3 + 109591450 * p ** 5 * q ** 8 * r ** 3 + 70627650 * p ** 2 * q ** 10 * r ** 3 - 1317150 * p ** 12 * q ** 2 * r ** 4 - 32857100 * p ** 9 * q ** 4 * r ** 4 - 219125575 * p ** 6 * q ** 6 * r ** 4 - 327565875 * p ** 3 * q ** 8 * r ** 4 - 13011875 * q ** 10 * r ** 4 + 16484150 * p ** 10 * q ** 2 * r ** 5 + 222242250 * p ** 7 * q ** 4 * r ** 5 + 642173750 * p ** 4 * q ** 6 * r ** 5 + 101263750 * p * q ** 8 * r ** 5 - 79345000 * p ** 8 * q ** 2 * r ** 6 - 433180000 * p ** 5 * q ** 4 * r ** 6 - 93731250 * p ** 2 * q ** 6 * r ** 6 - 74300000 * p ** 6 * q ** 2 * r ** 7 - 1057900000 * p ** 3 * q ** 4 * r ** 7 - 591175000 * q ** 6 * r ** 7 + 1891600000 * p ** 4 * q ** 2 * r ** 8 + 2796000000 * p * q ** 4 * r ** 8 - 4320000000 * p ** 2 * q ** 2 * r ** 9 - 16200 * p ** 13 * q ** 5 * s - 359500 * p ** 10 * q ** 7 * s - 2603825 * p ** 7 * q ** 9 * s - 4590375 * p ** 4 * q ** 11 * s + 12352500 * p * q ** 13 * s + 121500 * p ** 14 * q ** 3 * r * s + 3227400 * p ** 11 * q ** 5 * r * s + 27301725 * p ** 8 * q ** 7 * r * s + 59480975 * p ** 5 * q ** 9 * r * s - 137308875 * p ** 2 * q ** 11 * r * s - 218700 * p ** 15 * q * r ** 2 * s - 8903925 * p ** 12 * q ** 3 * r ** 2 * s - 100918225 * p ** 9 * q ** 5 * r ** 2 * s - 325291300 * p ** 6 * q ** 7 * r ** 2 * s + 365705000 * p ** 3 * q ** 9 * r ** 2 * s + 94342500 * q ** 11 * r ** 2 * s + 7632900 * p ** 13 * q * r ** 3 * s + 162995400 * p ** 10 * q ** 3 * r ** 3 * s + 974558975 * p ** 7 * q ** 5 * r ** 3 * s + 930991250 * p ** 4 * q ** 7 * r ** 3 * s - 495368750 * p * q ** 9 * r ** 3 * s - 97344900 * p ** 11 * q * r ** 4 * s - 1406739250 * p ** 8 * q ** 3 * r ** 4 * s - 5572526250 * p ** 5 * q ** 5 * r ** 4 * s - 1903987500 * p ** 2 * q ** 7 * r ** 4 * s + 678550000 * p ** 9 * q * r ** 5 * s + 8176215000 * p ** 6 * q ** 3 * r ** 5 * s + 18082050000 * p ** 3 * q ** 5 * r ** 5 * s + 5435843750 * q ** 7 * r ** 5 * s - 2979800000 * p ** 7 * q * r ** 6 * s - 29163500000 * p ** 4 * q ** 3 * r ** 6 * s - 27417500000 * p * q ** 5 * r ** 6 * s + 6282400000 * p ** 5 * q * r ** 7 * s + 48690000000 * p ** 2 * q ** 3 * r ** 7 * s - 2880000000 * p ** 3 * q * r ** 8 * s + 7200000000 * q ** 3 * r ** 8 * s - 109350 * p ** 15 * q ** 2 * s ** 2 - 2405700 * p ** 12 * q ** 4 * s ** 2 - 16125250 * p ** 9 * q ** 6 * s ** 2 - 4930000 * p ** 6 * q ** 8 * s ** 2 + 201150000 * p ** 3 * q ** 10 * s ** 2 - 243000000 * q ** 12 * s ** 2 + 328050 * p ** 16 * r * s ** 2 + 10552275 * p ** 13 * q ** 2 * r * s ** 2 + 88019100 * p ** 10 * q ** 4 * r * s ** 2 - 4208625 * p ** 7 * q ** 6 * r * s ** 2 - 1920390625 * p ** 4 * q ** 8 * r * s ** 2 + 1759537500 * p * q ** 10 * r * s ** 2 - 11955600 * p ** 14 * r ** 2 * s ** 2 - 196375050 * p ** 11 * q ** 2 * r ** 2 * s ** 2 - 555196250 * p ** 8 * q ** 4 * r ** 2 * s ** 2 + 4213270000 * p ** 5 * q ** 6 * r ** 2 * s ** 2 - 157468750 * p ** 2 * q ** 8 * r ** 2 * s ** 2 + 162656100 * p ** 12 * r ** 3 * s ** 2 + 1880870000 * p ** 9 * q ** 2 * r ** 3 * s ** 2 + 753684375 * p ** 6 * q ** 4 * r ** 3 * s ** 2 - 25423062500 * p ** 3 * q ** 6 * r ** 3 * s ** 2 - 14142031250 * q ** 8 * r ** 3 * s ** 2 - 1251948750 * p ** 10 * r ** 4 * s ** 2 - 12524475000 * p ** 7 * q ** 2 * r ** 4 * s ** 2 + 18067656250 * p ** 4 * q ** 4 * r ** 4 * s ** 2 + 60531875000 * p * q ** 6 * r ** 4 * s ** 2 + 6827725000 * p ** 8 * r ** 5 * s ** 2 + 57157000000 * p ** 5 * q ** 2 * r ** 5 * s ** 2 - 75844531250 * p ** 2 * q ** 4 * r ** 5 * s ** 2 - 24452500000 * p ** 6 * r ** 6 * s ** 2 - 144950000000 * p ** 3 * q ** 2 * r ** 6 * s ** 2 - 82109375000 * q ** 4 * r ** 6 * s ** 2 + 46950000000 * p ** 4 * r ** 7 * s ** 2 + 60000000000 * p * q ** 2 * r ** 7 * s ** 2 - 36000000000 * p ** 2 * r ** 8 * s ** 2 + 1549125 * p ** 14 * q * s ** 3 + 51873750 * p ** 11 * q ** 3 * s ** 3 + 599781250 * p ** 8 * q ** 5 * s ** 3 + 2421156250 * p ** 5 * q ** 7 * s ** 3 - 1693515625 * p ** 2 * q ** 9 * s ** 3 - 104884875 * p ** 12 * q * r * s ** 3 - 1937437500 * p ** 9 * q ** 3 * r * s ** 3 - 11461053125 * p ** 6 * q ** 5 * r * s ** 3 + 10299375000 * p ** 3 * q ** 7 * r * s ** 3 + 10551250000 * q ** 9 * r * s ** 3 + 1336263750 * p ** 10 * q * r ** 2 * s ** 3 + 23737250000 * p ** 7 * q ** 3 * r ** 2 * s ** 3 + 57136718750 * p ** 4 * q ** 5 * r ** 2 * s ** 3 - 8288906250 * p * q ** 7 * r ** 2 * s ** 3 - 10907218750 * p ** 8 * q * r ** 3 * s ** 3 - 160615000000 * p ** 5 * q ** 3 * r ** 3 * s ** 3 - 111134687500 * p ** 2 * q ** 5 * r ** 3 * s ** 3 + 46743125000 * p ** 6 * q * r ** 4 * s ** 3 + 570509375000 * p ** 3 * q ** 3 * r ** 4 * s ** 3 + 274839843750 * q ** 5 * r ** 4 * s ** 3 - 73312500000 * p ** 4 * q * r ** 5 * s ** 3 - 145437500000 * p * q ** 3 * r ** 5 * s ** 3 + 8750000000 * p ** 2 * q * r ** 6 * s ** 3 + 180000000000 * q * r ** 7 * s ** 3 + 15946875 * p ** 13 * s ** 4 + 1265625 * p ** 10 * q ** 2 * s ** 4 - 3282343750 * p ** 7 * q ** 4 * s ** 4 - 38241406250 * p ** 4 * q ** 6 * s ** 4 - 40136718750 * p * q ** 8 * s ** 4 - 113146875 * p ** 11 * r * s ** 4 - 2302734375 * p ** 8 * q ** 2 * r * s ** 4 + 68450156250 * p ** 5 * q ** 4 * r * s ** 4 + 177376562500 * p ** 2 * q ** 6 * r * s ** 4 + 3164062500 * p ** 9 * r ** 2 * s ** 4 + 14392890625 * p ** 6 * q ** 2 * r ** 2 * s ** 4 - 543781250000 * p ** 3 * q ** 4 * r ** 2 * s ** 4 - 319769531250 * q ** 6 * r ** 2 * s ** 4 - 21048281250 * p ** 7 * r ** 3 * s ** 4 - 240687500000 * p ** 4 * q ** 2 * r ** 3 * s ** 4 - 228164062500 * p * q ** 4 * r ** 3 * s ** 4 + 23062500000 * p ** 5 * r ** 4 * s ** 4 + 300410156250 * p ** 2 * q ** 2 * r ** 4 * s ** 4 + 93437500000 * p ** 3 * r ** 5 * s ** 4 - 1141015625000 * q ** 2 * r ** 5 * s ** 4 - 187500000000 * p * r ** 6 * s ** 4 + 1761328125 * p ** 9 * q * s ** 5 - 3177734375 * p ** 6 * q ** 3 * s ** 5 + 60019531250 * p ** 3 * q ** 5 * s ** 5 + 108398437500 * q ** 7 * s ** 5 + 24106640625 * p ** 7 * q * r * s ** 5 + 429589843750 * p ** 4 * q ** 3 * r * s ** 5 + 410371093750 * p * q ** 5 * r * s ** 5 - 23582031250 * p ** 5 * q * r ** 2 * s ** 5 + 202441406250 * p ** 2 * q ** 3 * r ** 2 * s ** 5 - 383203125000 * p ** 3 * q * r ** 3 * s ** 5 + 2232910156250 * q ** 3 * r ** 3 * s ** 5 + 1500000000000 * p * q * r ** 4 * s ** 5 - 13710937500 * p ** 8 * s ** 6 - 202832031250 * p ** 5 * q ** 2 * s ** 6 - 531738281250 * p ** 2 * q ** 4 * s ** 6 + 73330078125 * p ** 6 * r * s ** 6 - 3906250000 * p ** 3 * q ** 2 * r * s ** 6 - 1275878906250 * q ** 4 * r * s ** 6 - 121093750000 * p ** 4 * r ** 2 * s ** 6 - 3308593750000 * p * q ** 2 * r ** 2 * s ** 6 + 18066406250 * p ** 2 * r ** 3 * s ** 6 - 244140625000 * r ** 4 * s ** 6 + 327148437500 * p ** 4 * q * s ** 7 + 1672363281250 * p * q ** 3 * s ** 7 + 446777343750 * p ** 2 * q * r * s ** 7 + 1232910156250 * q * r ** 2 * s ** 7 - 274658203125 * p ** 3 * s ** 8 - 1068115234375 * q ** 2 * s ** 8 - 61035156250 * p * r * s ** 8
        b[4][3] = 200 * p ** 9 * q ** 8 + 7550 * p ** 6 * q ** 10 + 78650 * p ** 3 * q ** 12 + 248400 * q ** 14 - 4800 * p ** 10 * q ** 6 * r - 164300 * p ** 7 * q ** 8 * r - 1709575 * p ** 4 * q ** 10 * r - 5566500 * p * q ** 12 * r + 31050 * p ** 11 * q ** 4 * r ** 2 + 1116175 * p ** 8 * q ** 6 * r ** 2 + 12674650 * p ** 5 * q ** 8 * r ** 2 + 45333850 * p ** 2 * q ** 10 * r ** 2 - 60750 * p ** 12 * q ** 2 * r ** 3 - 2872725 * p ** 9 * q ** 4 * r ** 3 - 40403050 * p ** 6 * q ** 6 * r ** 3 - 173564375 * p ** 3 * q ** 8 * r ** 3 - 11242250 * q ** 10 * r ** 3 + 2174100 * p ** 10 * q ** 2 * r ** 4 + 54010000 * p ** 7 * q ** 4 * r ** 4 + 331074875 * p ** 4 * q ** 6 * r ** 4 + 114173750 * p * q ** 8 * r ** 4 - 24858500 * p ** 8 * q ** 2 * r ** 5 - 300875000 * p ** 5 * q ** 4 * r ** 5 - 319430625 * p ** 2 * q ** 6 * r ** 5 + 69810000 * p ** 6 * q ** 2 * r ** 6 - 23900000 * p ** 3 * q ** 4 * r ** 6 - 294662500 * q ** 6 * r ** 6 + 524200000 * p ** 4 * q ** 2 * r ** 7 + 1432000000 * p * q ** 4 * r ** 7 - 2340000000 * p ** 2 * q ** 2 * r ** 8 + 5400 * p ** 11 * q ** 5 * s + 310400 * p ** 8 * q ** 7 * s + 3591725 * p ** 5 * q ** 9 * s + 11556750 * p ** 2 * q ** 11 * s - 105300 * p ** 12 * q ** 3 * r * s - 4234650 * p ** 9 * q ** 5 * r * s - 49928875 * p ** 6 * q ** 7 * r * s - 174078125 * p ** 3 * q ** 9 * r * s + 18000000 * q ** 11 * r * s + 364500 * p ** 13 * q * r ** 2 * s + 15763050 * p ** 10 * q ** 3 * r ** 2 * s + 220187400 * p ** 7 * q ** 5 * r ** 2 * s + 929609375 * p ** 4 * q ** 7 * r ** 2 * s - 43653125 * p * q ** 9 * r ** 2 * s - 13427100 * p ** 11 * q * r ** 3 * s - 346066250 * p ** 8 * q ** 3 * r ** 3 * s - 2287673375 * p ** 5 * q ** 5 * r ** 3 * s - 1403903125 * p ** 2 * q ** 7 * r ** 3 * s + 184586000 * p ** 9 * q * r ** 4 * s + 2983460000 * p ** 6 * q ** 3 * r ** 4 * s + 8725818750 * p ** 3 * q ** 5 * r ** 4 * s + 2527734375 * q ** 7 * r ** 4 * s - 1284480000 * p ** 7 * q * r ** 5 * s - 13138250000 * p ** 4 * q ** 3 * r ** 5 * s - 14001625000 * p * q ** 5 * r ** 5 * s + 4224800000 * p ** 5 * q * r ** 6 * s + 27460000000 * p ** 2 * q ** 3 * r ** 6 * s - 3760000000 * p ** 3 * q * r ** 7 * s + 3900000000 * q ** 3 * r ** 7 * s + 36450 * p ** 13 * q ** 2 * s ** 2 + 2765475 * p ** 10 * q ** 4 * s ** 2 + 34027625 * p ** 7 * q ** 6 * s ** 2 + 97375000 * p ** 4 * q ** 8 * s ** 2 - 88275000 * p * q ** 10 * s ** 2 - 546750 * p ** 14 * r * s ** 2 - 21961125 * p ** 11 * q ** 2 * r * s ** 2 - 273059375 * p ** 8 * q ** 4 * r * s ** 2 - 761562500 * p ** 5 * q ** 6 * r * s ** 2 + 1869656250 * p ** 2 * q ** 8 * r * s ** 2 + 20545650 * p ** 12 * r ** 2 * s ** 2 + 473934375 * p ** 9 * q ** 2 * r ** 2 * s ** 2 + 1758053125 * p ** 6 * q ** 4 * r ** 2 * s ** 2 - 8743359375 * p ** 3 * q ** 6 * r ** 2 * s ** 2 - 4154375000 * q ** 8 * r ** 2 * s ** 2 - 296559000 * p ** 10 * r ** 3 * s ** 2 - 4065056250 * p ** 7 * q ** 2 * r ** 3 * s ** 2 - 186328125 * p ** 4 * q ** 4 * r ** 3 * s ** 2 + 19419453125 * p * q ** 6 * r ** 3 * s ** 2 + 2326262500 * p ** 8 * r ** 4 * s ** 2 + 21189375000 * p ** 5 * q ** 2 * r ** 4 * s ** 2 - 26301953125 * p ** 2 * q ** 4 * r ** 4 * s ** 2 - 10513250000 * p ** 6 * r ** 5 * s ** 2 - 69937500000 * p ** 3 * q ** 2 * r ** 5 * s ** 2 - 42257812500 * q ** 4 * r ** 5 * s ** 2 + 23375000000 * p ** 4 * r ** 6 * s ** 2 + 40750000000 * p * q ** 2 * r ** 6 * s ** 2 - 19500000000 * p ** 2 * r ** 7 * s ** 2 + 4009500 * p ** 12 * q * s ** 3 + 36140625 * p ** 9 * q ** 3 * s ** 3 - 335459375 * p ** 6 * q ** 5 * s ** 3 - 2695312500 * p ** 3 * q ** 7 * s ** 3 - 1486250000 * q ** 9 * s ** 3 + 102515625 * p ** 10 * q * r * s ** 3 + 4006812500 * p ** 7 * q ** 3 * r * s ** 3 + 27589609375 * p ** 4 * q ** 5 * r * s ** 3 + 20195312500 * p * q ** 7 * r * s ** 3 - 2792812500 * p ** 8 * q * r ** 2 * s ** 3 - 44115156250 * p ** 5 * q ** 3 * r ** 2 * s ** 3 - 72609453125 * p ** 2 * q ** 5 * r ** 2 * s ** 3 + 18752500000 * p ** 6 * q * r ** 3 * s ** 3 + 218140625000 * p ** 3 * q ** 3 * r ** 3 * s ** 3 + 109940234375 * q ** 5 * r ** 3 * s ** 3 - 21893750000 * p ** 4 * q * r ** 4 * s ** 3 - 65187500000 * p * q ** 3 * r ** 4 * s ** 3 - 31000000000 * p ** 2 * q * r ** 5 * s ** 3 + 97500000000 * q * r ** 6 * s ** 3 - 86568750 * p ** 11 * s ** 4 - 1955390625 * p ** 8 * q ** 2 * s ** 4 - 8960781250 * p ** 5 * q ** 4 * s ** 4 - 1357812500 * p ** 2 * q ** 6 * s ** 4 + 1657968750 * p ** 9 * r * s ** 4 + 10467187500 * p ** 6 * q ** 2 * r * s ** 4 - 55292968750 * p ** 3 * q ** 4 * r * s ** 4 - 60683593750 * q ** 6 * r * s ** 4 - 11473593750 * p ** 7 * r ** 2 * s ** 4 - 123281250000 * p ** 4 * q ** 2 * r ** 2 * s ** 4 - 164912109375 * p * q ** 4 * r ** 2 * s ** 4 + 13150000000 * p ** 5 * r ** 3 * s ** 4 + 190751953125 * p ** 2 * q ** 2 * r ** 3 * s ** 4 + 61875000000 * p ** 3 * r ** 4 * s ** 4 - 467773437500 * q ** 2 * r ** 4 * s ** 4 - 118750000000 * p * r ** 5 * s ** 4 + 7583203125 * p ** 7 * q * s ** 5 + 54638671875 * p ** 4 * q ** 3 * s ** 5 + 39423828125 * p * q ** 5 * s ** 5 + 32392578125 * p ** 5 * q * r * s ** 5 + 278515625000 * p ** 2 * q ** 3 * r * s ** 5 - 298339843750 * p ** 3 * q * r ** 2 * s ** 5 + 560791015625 * q ** 3 * r ** 2 * s ** 5 + 720703125000 * p * q * r ** 3 * s ** 5 - 19687500000 * p ** 6 * s ** 6 - 159667968750 * p ** 3 * q ** 2 * s ** 6 - 72265625000 * q ** 4 * s ** 6 + 116699218750 * p ** 4 * r * s ** 6 - 924072265625 * p * q ** 2 * r * s ** 6 - 156005859375 * p ** 2 * r ** 2 * s ** 6 - 112304687500 * r ** 3 * s ** 6 + 349121093750 * p ** 2 * q * s ** 7 + 396728515625 * q * r * s ** 7 - 213623046875 * p * s ** 8
        b[4][2] = -600 * p ** 10 * q ** 6 - 18450 * p ** 7 * q ** 8 - 174000 * p ** 4 * q ** 10 - 518400 * p * q ** 12 + 5400 * p ** 11 * q ** 4 * r + 197550 * p ** 8 * q ** 6 * r + 2147775 * p ** 5 * q ** 8 * r + 7219800 * p ** 2 * q ** 10 * r - 12150 * p ** 12 * q ** 2 * r ** 2 - 662200 * p ** 9 * q ** 4 * r ** 2 - 9274775 * p ** 6 * q ** 6 * r ** 2 - 38330625 * p ** 3 * q ** 8 * r ** 2 - 5508000 * q ** 10 * r ** 2 + 656550 * p ** 10 * q ** 2 * r ** 3 + 16233750 * p ** 7 * q ** 4 * r ** 3 + 97335875 * p ** 4 * q ** 6 * r ** 3 + 58271250 * p * q ** 8 * r ** 3 - 9845500 * p ** 8 * q ** 2 * r ** 4 - 119464375 * p ** 5 * q ** 4 * r ** 4 - 194431875 * p ** 2 * q ** 6 * r ** 4 + 49465000 * p ** 6 * q ** 2 * r ** 5 + 166000000 * p ** 3 * q ** 4 * r ** 5 - 80793750 * q ** 6 * r ** 5 + 54400000 * p ** 4 * q ** 2 * r ** 6 + 377750000 * p * q ** 4 * r ** 6 - 630000000 * p ** 2 * q ** 2 * r ** 7 - 16200 * p ** 12 * q ** 3 * s - 459300 * p ** 9 * q ** 5 * s - 4207225 * p ** 6 * q ** 7 * s - 10827500 * p ** 3 * q ** 9 * s + 13635000 * q ** 11 * s + 72900 * p ** 13 * q * r * s + 2877300 * p ** 10 * q ** 3 * r * s + 33239700 * p ** 7 * q ** 5 * r * s + 107080625 * p ** 4 * q ** 7 * r * s - 114975000 * p * q ** 9 * r * s - 3601800 * p ** 11 * q * r ** 2 * s - 75214375 * p ** 8 * q ** 3 * r ** 2 * s - 387073250 * p ** 5 * q ** 5 * r ** 2 * s + 55540625 * p ** 2 * q ** 7 * r ** 2 * s + 53793000 * p ** 9 * q * r ** 3 * s + 687176875 * p ** 6 * q ** 3 * r ** 3 * s + 1670018750 * p ** 3 * q ** 5 * r ** 3 * s + 665234375 * q ** 7 * r ** 3 * s - 391570000 * p ** 7 * q * r ** 4 * s - 3420125000 * p ** 4 * q ** 3 * r ** 4 * s - 3609625000 * p * q ** 5 * r ** 4 * s + 1365600000 * p ** 5 * q * r ** 5 * s + 7236250000 * p ** 2 * q ** 3 * r ** 5 * s - 1220000000 * p ** 3 * q * r ** 6 * s + 1050000000 * q ** 3 * r ** 6 * s - 109350 * p ** 14 * s ** 2 - 3065850 * p ** 11 * q ** 2 * s ** 2 - 26908125 * p ** 8 * q ** 4 * s ** 2 - 44606875 * p ** 5 * q ** 6 * s ** 2 + 269812500 * p ** 2 * q ** 8 * s ** 2 + 5200200 * p ** 12 * r * s ** 2 + 81826875 * p ** 9 * q ** 2 * r * s ** 2 + 155378125 * p ** 6 * q ** 4 * r * s ** 2 - 1936203125 * p ** 3 * q ** 6 * r * s ** 2 - 998437500 * q ** 8 * r * s ** 2 - 77145750 * p ** 10 * r ** 2 * s ** 2 - 745528125 * p ** 7 * q ** 2 * r ** 2 * s ** 2 + 683437500 * p ** 4 * q ** 4 * r ** 2 * s ** 2 + 4083359375 * p * q ** 6 * r ** 2 * s ** 2 + 593287500 * p ** 8 * r ** 3 * s ** 2 + 4799375000 * p ** 5 * q ** 2 * r ** 3 * s ** 2 - 4167578125 * p ** 2 * q ** 4 * r ** 3 * s ** 2 - 2731125000 * p ** 6 * r ** 4 * s ** 2 - 18668750000 * p ** 3 * q ** 2 * r ** 4 * s ** 2 - 10480468750 * q ** 4 * r ** 4 * s ** 2 + 6200000000 * p ** 4 * r ** 5 * s ** 2 + 11750000000 * p * q ** 2 * r ** 5 * s ** 2 - 5250000000 * p ** 2 * r ** 6 * s ** 2 + 26527500 * p ** 10 * q * s ** 3 + 526031250 * p ** 7 * q ** 3 * s ** 3 + 3160703125 * p ** 4 * q ** 5 * s ** 3 + 2650312500 * p * q ** 7 * s ** 3 - 448031250 * p ** 8 * q * r * s ** 3 - 6682968750 * p ** 5 * q ** 3 * r * s ** 3 - 11642812500 * p ** 2 * q ** 5 * r * s ** 3 + 2553203125 * p ** 6 * q * r ** 2 * s ** 3 + 37234375000 * p ** 3 * q ** 3 * r ** 2 * s ** 3 + 21871484375 * q ** 5 * r ** 2 * s ** 3 + 2803125000 * p ** 4 * q * r ** 3 * s ** 3 - 10796875000 * p * q ** 3 * r ** 3 * s ** 3 - 16656250000 * p ** 2 * q * r ** 4 * s ** 3 + 26250000000 * q * r ** 5 * s ** 3 - 75937500 * p ** 9 * s ** 4 - 704062500 * p ** 6 * q ** 2 * s ** 4 - 8363281250 * p ** 3 * q ** 4 * s ** 4 - 10398437500 * q ** 6 * s ** 4 + 197578125 * p ** 7 * r * s ** 4 - 16441406250 * p ** 4 * q ** 2 * r * s ** 4 - 24277343750 * p * q ** 4 * r * s ** 4 - 5716015625 * p ** 5 * r ** 2 * s ** 4 + 31728515625 * p ** 2 * q ** 2 * r ** 2 * s ** 4 + 27031250000 * p ** 3 * r ** 3 * s ** 4 - 92285156250 * q ** 2 * r ** 3 * s ** 4 - 33593750000 * p * r ** 4 * s ** 4 + 10394531250 * p ** 5 * q * s ** 5 + 38037109375 * p ** 2 * q ** 3 * s ** 5 - 48144531250 * p ** 3 * q * r * s ** 5 + 74462890625 * q ** 3 * r * s ** 5 + 121093750000 * p * q * r ** 2 * s ** 5 - 2197265625 * p ** 4 * s ** 6 - 92529296875 * p * q ** 2 * s ** 6 + 15380859375 * p ** 2 * r * s ** 6 - 31738281250 * r ** 2 * s ** 6 + 54931640625 * q * s ** 7
        b[4][1] = 200 * p ** 8 * q ** 6 + 2950 * p ** 5 * q ** 8 + 10800 * p ** 2 * q ** 10 - 1800 * p ** 9 * q ** 4 * r - 49650 * p ** 6 * q ** 6 * r - 403375 * p ** 3 * q ** 8 * r - 999000 * q ** 10 * r + 4050 * p ** 10 * q ** 2 * r ** 2 + 236625 * p ** 7 * q ** 4 * r ** 2 + 3109500 * p ** 4 * q ** 6 * r ** 2 + 11463750 * p * q ** 8 * r ** 2 - 331500 * p ** 8 * q ** 2 * r ** 3 - 7818125 * p ** 5 * q ** 4 * r ** 3 - 41411250 * p ** 2 * q ** 6 * r ** 3 + 4782500 * p ** 6 * q ** 2 * r ** 4 + 47475000 * p ** 3 * q ** 4 * r ** 4 - 16728125 * q ** 6 * r ** 4 - 8700000 * p ** 4 * q ** 2 * r ** 5 + 81750000 * p * q ** 4 * r ** 5 - 135000000 * p ** 2 * q ** 2 * r ** 6 + 5400 * p ** 10 * q ** 3 * s + 144200 * p ** 7 * q ** 5 * s + 939375 * p ** 4 * q ** 7 * s + 1012500 * p * q ** 9 * s - 24300 * p ** 11 * q * r * s - 1169250 * p ** 8 * q ** 3 * r * s - 14027250 * p ** 5 * q ** 5 * r * s - 44446875 * p ** 2 * q ** 7 * r * s + 2011500 * p ** 9 * q * r ** 2 * s + 49330625 * p ** 6 * q ** 3 * r ** 2 * s + 272009375 * p ** 3 * q ** 5 * r ** 2 * s + 104062500 * q ** 7 * r ** 2 * s - 34660000 * p ** 7 * q * r ** 3 * s - 455062500 * p ** 4 * q ** 3 * r ** 3 * s - 625906250 * p * q ** 5 * r ** 3 * s + 210200000 * p ** 5 * q * r ** 4 * s + 1298750000 * p ** 2 * q ** 3 * r ** 4 * s - 240000000 * p ** 3 * q * r ** 5 * s + 225000000 * q ** 3 * r ** 5 * s + 36450 * p ** 12 * s ** 2 + 1231875 * p ** 9 * q ** 2 * s ** 2 + 10712500 * p ** 6 * q ** 4 * s ** 2 + 21718750 * p ** 3 * q ** 6 * s ** 2 + 16875000 * q ** 8 * s ** 2 - 2814750 * p ** 10 * r * s ** 2 - 67612500 * p ** 7 * q ** 2 * r * s ** 2 - 345156250 * p ** 4 * q ** 4 * r * s ** 2 - 283125000 * p * q ** 6 * r * s ** 2 + 51300000 * p ** 8 * r ** 2 * s ** 2 + 734531250 * p ** 5 * q ** 2 * r ** 2 * s ** 2 + 1267187500 * p ** 2 * q ** 4 * r ** 2 * s ** 2 - 384312500 * p ** 6 * r ** 3 * s ** 2 - 3912500000 * p ** 3 * q ** 2 * r ** 3 * s ** 2 - 1822265625 * q ** 4 * r ** 3 * s ** 2 + 1112500000 * p ** 4 * r ** 4 * s ** 2 + 2437500000 * p * q ** 2 * r ** 4 * s ** 2 - 1125000000 * p ** 2 * r ** 5 * s ** 2 - 72578125 * p ** 5 * q ** 3 * s ** 3 - 189296875 * p ** 2 * q ** 5 * s ** 3 + 127265625 * p ** 6 * q * r * s ** 3 + 1415625000 * p ** 3 * q ** 3 * r * s ** 3 + 1229687500 * q ** 5 * r * s ** 3 + 1448437500 * p ** 4 * q * r ** 2 * s ** 3 + 2218750000 * p * q ** 3 * r ** 2 * s ** 3 - 4031250000 * p ** 2 * q * r ** 3 * s ** 3 + 5625000000 * q * r ** 4 * s ** 3 - 132890625 * p ** 7 * s ** 4 - 529296875 * p ** 4 * q ** 2 * s ** 4 - 175781250 * p * q ** 4 * s ** 4 - 401953125 * p ** 5 * r * s ** 4 - 4482421875 * p ** 2 * q ** 2 * r * s ** 4 + 4140625000 * p ** 3 * r ** 2 * s ** 4 - 10498046875 * q ** 2 * r ** 2 * s ** 4 - 7031250000 * p * r ** 3 * s ** 4 + 1220703125 * p ** 3 * q * s ** 5 + 1953125000 * q ** 3 * s ** 5 + 14160156250 * p * q * r * s ** 5 - 1708984375 * p ** 2 * s ** 6 - 3662109375 * r * s ** 6
        b[4][0] = -4600 * p ** 6 * q ** 6 - 67850 * p ** 3 * q ** 8 - 248400 * q ** 10 + 38900 * p ** 7 * q ** 4 * r + 679575 * p ** 4 * q ** 6 * r + 2866500 * p * q ** 8 * r - 81900 * p ** 8 * q ** 2 * r ** 2 - 2009750 * p ** 5 * q ** 4 * r ** 2 - 10783750 * p ** 2 * q ** 6 * r ** 2 + 1478750 * p ** 6 * q ** 2 * r ** 3 + 14165625 * p ** 3 * q ** 4 * r ** 3 - 2743750 * q ** 6 * r ** 3 - 5450000 * p ** 4 * q ** 2 * r ** 4 + 12687500 * p * q ** 4 * r ** 4 - 22500000 * p ** 2 * q ** 2 * r ** 5 - 101700 * p ** 8 * q ** 3 * s - 1700975 * p ** 5 * q ** 5 * s - 7061250 * p ** 2 * q ** 7 * s + 423900 * p ** 9 * q * r * s + 9292375 * p ** 6 * q ** 3 * r * s + 50438750 * p ** 3 * q ** 5 * r * s + 20475000 * q ** 7 * r * s - 7852500 * p ** 7 * q * r ** 2 * s - 87765625 * p ** 4 * q ** 3 * r ** 2 * s - 121609375 * p * q ** 5 * r ** 2 * s + 47700000 * p ** 5 * q * r ** 3 * s + 264687500 * p ** 2 * q ** 3 * r ** 3 * s - 65000000 * p ** 3 * q * r ** 4 * s + 37500000 * q ** 3 * r ** 4 * s - 534600 * p ** 10 * s ** 2 - 10344375 * p ** 7 * q ** 2 * s ** 2 - 54859375 * p ** 4 * q ** 4 * s ** 2 - 40312500 * p * q ** 6 * s ** 2 + 10158750 * p ** 8 * r * s ** 2 + 117778125 * p ** 5 * q ** 2 * r * s ** 2 + 192421875 * p ** 2 * q ** 4 * r * s ** 2 - 70593750 * p ** 6 * r ** 2 * s ** 2 - 685312500 * p ** 3 * q ** 2 * r ** 2 * s ** 2 - 334375000 * q ** 4 * r ** 2 * s ** 2 + 193750000 * p ** 4 * r ** 3 * s ** 2 + 500000000 * p * q ** 2 * r ** 3 * s ** 2 - 187500000 * p ** 2 * r ** 4 * s ** 2 + 8437500 * p ** 6 * q * s ** 3 + 159218750 * p ** 3 * q ** 3 * s ** 3 + 220625000 * q ** 5 * s ** 3 + 353828125 * p ** 4 * q * r * s ** 3 + 412500000 * p * q ** 3 * r * s ** 3 - 1023437500 * p ** 2 * q * r ** 2 * s ** 3 + 937500000 * q * r ** 3 * s ** 3 - 206015625 * p ** 5 * s ** 4 - 701171875 * p ** 2 * q ** 2 * s ** 4 + 998046875 * p ** 3 * r * s ** 4 - 1308593750 * q ** 2 * r * s ** 4 - 1367187500 * p * r ** 2 * s ** 4 + 1708984375 * p * q * s ** 5 - 976562500 * s ** 6
        return b

    @property
    def o(self):
        p, q, r, s = (self.p, self.q, self.r, self.s)
        o = [0] * 6
        o[5] = -1600 * p ** 10 * q ** 10 - 23600 * p ** 7 * q ** 12 - 86400 * p ** 4 * q ** 14 + 24800 * p ** 11 * q ** 8 * r + 419200 * p ** 8 * q ** 10 * r + 1850450 * p ** 5 * q ** 12 * r + 896400 * p ** 2 * q ** 14 * r - 138800 * p ** 12 * q ** 6 * r ** 2 - 2921900 * p ** 9 * q ** 8 * r ** 2 - 17295200 * p ** 6 * q ** 10 * r ** 2 - 27127750 * p ** 3 * q ** 12 * r ** 2 - 26076600 * q ** 14 * r ** 2 + 325800 * p ** 13 * q ** 4 * r ** 3 + 9993850 * p ** 10 * q ** 6 * r ** 3 + 88010500 * p ** 7 * q ** 8 * r ** 3 + 274047650 * p ** 4 * q ** 10 * r ** 3 + 410171400 * p * q ** 12 * r ** 3 - 259200 * p ** 14 * q ** 2 * r ** 4 - 17147100 * p ** 11 * q ** 4 * r ** 4 - 254289150 * p ** 8 * q ** 6 * r ** 4 - 1318548225 * p ** 5 * q ** 8 * r ** 4 - 2633598475 * p ** 2 * q ** 10 * r ** 4 + 12636000 * p ** 12 * q ** 2 * r ** 5 + 388911000 * p ** 9 * q ** 4 * r ** 5 + 3269704725 * p ** 6 * q ** 6 * r ** 5 + 8791192300 * p ** 3 * q ** 8 * r ** 5 + 93560575 * q ** 10 * r ** 5 - 228361600 * p ** 10 * q ** 2 * r ** 6 - 3951199200 * p ** 7 * q ** 4 * r ** 6 - 16276981100 * p ** 4 * q ** 6 * r ** 6 - 1597227000 * p * q ** 8 * r ** 6 + 1947899200 * p ** 8 * q ** 2 * r ** 7 + 17037648000 * p ** 5 * q ** 4 * r ** 7 + 8919740000 * p ** 2 * q ** 6 * r ** 7 - 7672160000 * p ** 6 * q ** 2 * r ** 8 - 15496000000 * p ** 3 * q ** 4 * r ** 8 + 4224000000 * q ** 6 * r ** 8 + 9968000000 * p ** 4 * q ** 2 * r ** 9 - 8640000000 * p * q ** 4 * r ** 9 + 4800000000 * p ** 2 * q ** 2 * r ** 10 - 55200 * p ** 12 * q ** 7 * s - 685600 * p ** 9 * q ** 9 * s + 1028250 * p ** 6 * q ** 11 * s + 37650000 * p ** 3 * q ** 13 * s + 111375000 * q ** 15 * s + 583200 * p ** 13 * q ** 5 * r * s + 9075600 * p ** 10 * q ** 7 * r * s - 883150 * p ** 7 * q ** 9 * r * s - 506830750 * p ** 4 * q ** 11 * r * s - 1793137500 * p * q ** 13 * r * s - 1852200 * p ** 14 * q ** 3 * r ** 2 * s - 41435250 * p ** 11 * q ** 5 * r ** 2 * s - 80566700 * p ** 8 * q ** 7 * r ** 2 * s + 2485673600 * p ** 5 * q ** 9 * r ** 2 * s + 11442286125 * p ** 2 * q ** 11 * r ** 2 * s + 1555200 * p ** 15 * q * r ** 3 * s + 80846100 * p ** 12 * q ** 3 * r ** 3 * s + 564906800 * p ** 9 * q ** 5 * r ** 3 * s - 4493012400 * p ** 6 * q ** 7 * r ** 3 * s - 35492391250 * p ** 3 * q ** 9 * r ** 3 * s - 789931875 * q ** 11 * r ** 3 * s - 71766000 * p ** 13 * q * r ** 4 * s - 1551149200 * p ** 10 * q ** 3 * r ** 4 * s - 1773437900 * p ** 7 * q ** 5 * r ** 4 * s + 51957593125 * p ** 4 * q ** 7 * r ** 4 * s + 14964765625 * p * q ** 9 * r ** 4 * s + 1231569600 * p ** 11 * q * r ** 5 * s + 12042977600 * p ** 8 * q ** 3 * r ** 5 * s - 27151011200 * p ** 5 * q ** 5 * r ** 5 * s - 88080610000 * p ** 2 * q ** 7 * r ** 5 * s - 9912995200 * p ** 9 * q * r ** 6 * s - 29448104000 * p ** 6 * q ** 3 * r ** 6 * s + 144954840000 * p ** 3 * q ** 5 * r ** 6 * s - 44601300000 * q ** 7 * r ** 6 * s + 35453760000 * p ** 7 * q * r ** 7 * s - 63264000000 * p ** 4 * q ** 3 * r ** 7 * s + 60544000000 * p * q ** 5 * r ** 7 * s - 30048000000 * p ** 5 * q * r ** 8 * s + 37040000000 * p ** 2 * q ** 3 * r ** 8 * s - 60800000000 * p ** 3 * q * r ** 9 * s - 48000000000 * q ** 3 * r ** 9 * s - 615600 * p ** 14 * q ** 4 * s ** 2 - 10524500 * p ** 11 * q ** 6 * s ** 2 - 33831250 * p ** 8 * q ** 8 * s ** 2 + 222806250 * p ** 5 * q ** 10 * s ** 2 + 1099687500 * p ** 2 * q ** 12 * s ** 2 + 3353400 * p ** 15 * q ** 2 * r * s ** 2 + 74269350 * p ** 12 * q ** 4 * r * s ** 2 + 276445750 * p ** 9 * q ** 6 * r * s ** 2 - 2618600000 * p ** 6 * q ** 8 * r * s ** 2 - 14473243750 * p ** 3 * q ** 10 * r * s ** 2 + 1383750000 * q ** 12 * r * s ** 2 - 2332800 * p ** 16 * r ** 2 * s ** 2 - 132750900 * p ** 13 * q ** 2 * r ** 2 * s ** 2 - 900775150 * p ** 10 * q ** 4 * r ** 2 * s ** 2 + 8249244500 * p ** 7 * q ** 6 * r ** 2 * s ** 2 + 59525796875 * p ** 4 * q ** 8 * r ** 2 * s ** 2 - 40292868750 * p * q ** 10 * r ** 2 * s ** 2 + 128304000 * p ** 14 * r ** 3 * s ** 2 + 3160232100 * p ** 11 * q ** 2 * r ** 3 * s ** 2 + 8329580000 * p ** 8 * q ** 4 * r ** 3 * s ** 2 - 45558458750 * p ** 5 * q ** 6 * r ** 3 * s ** 2 + 297252890625 * p ** 2 * q ** 8 * r ** 3 * s ** 2 - 2769854400 * p ** 12 * r ** 4 * s ** 2 - 37065970000 * p ** 9 * q ** 2 * r ** 4 * s ** 2 - 90812546875 * p ** 6 * q ** 4 * r ** 4 * s ** 2 - 627902000000 * p ** 3 * q ** 6 * r ** 4 * s ** 2 + 181347421875 * q ** 8 * r ** 4 * s ** 2 + 30946932800 * p ** 10 * r ** 5 * s ** 2 + 249954680000 * p ** 7 * q ** 2 * r ** 5 * s ** 2 + 802954812500 * p ** 4 * q ** 4 * r ** 5 * s ** 2 - 80900000000 * p * q ** 6 * r ** 5 * s ** 2 - 192137320000 * p ** 8 * r ** 6 * s ** 2 - 932641600000 * p ** 5 * q ** 2 * r ** 6 * s ** 2 - 943242500000 * p ** 2 * q ** 4 * r ** 6 * s ** 2 + 658412000000 * p ** 6 * r ** 7 * s ** 2 + 1930720000000 * p ** 3 * q ** 2 * r ** 7 * s ** 2 + 593800000000 * q ** 4 * r ** 7 * s ** 2 - 1162800000000 * p ** 4 * r ** 8 * s ** 2 - 280000000000 * p * q ** 2 * r ** 8 * s ** 2 + 840000000000 * p ** 2 * r ** 9 * s ** 2 - 2187000 * p ** 16 * q * s ** 3 - 47418750 * p ** 13 * q ** 3 * s ** 3 - 180618750 * p ** 10 * q ** 5 * s ** 3 + 2231250000 * p ** 7 * q ** 7 * s ** 3 + 17857734375 * p ** 4 * q ** 9 * s ** 3 + 29882812500 * p * q ** 11 * s ** 3 + 24664500 * p ** 14 * q * r * s ** 3 - 853368750 * p ** 11 * q ** 3 * r * s ** 3 - 25939693750 * p ** 8 * q ** 5 * r * s ** 3 - 177541562500 * p ** 5 * q ** 7 * r * s ** 3 - 297978828125 * p ** 2 * q ** 9 * r * s ** 3 - 153468000 * p ** 12 * q * r ** 2 * s ** 3 + 30188125000 * p ** 9 * q ** 3 * r ** 2 * s ** 3 + 344049821875 * p ** 6 * q ** 5 * r ** 2 * s ** 3 + 534026875000 * p ** 3 * q ** 7 * r ** 2 * s ** 3 - 340726484375 * q ** 9 * r ** 2 * s ** 3 - 9056190000 * p ** 10 * q * r ** 3 * s ** 3 - 322314687500 * p ** 7 * q ** 3 * r ** 3 * s ** 3 - 769632109375 * p ** 4 * q ** 5 * r ** 3 * s ** 3 - 83276875000 * p * q ** 7 * r ** 3 * s ** 3 + 164061000000 * p ** 8 * q * r ** 4 * s ** 3 + 1381358750000 * p ** 5 * q ** 3 * r ** 4 * s ** 3 + 3088020000000 * p ** 2 * q ** 5 * r ** 4 * s ** 3 - 1267655000000 * p ** 6 * q * r ** 5 * s ** 3 - 7642630000000 * p ** 3 * q ** 3 * r ** 5 * s ** 3 - 2759877500000 * q ** 5 * r ** 5 * s ** 3 + 4597760000000 * p ** 4 * q * r ** 6 * s ** 3 + 1846200000000 * p * q ** 3 * r ** 6 * s ** 3 - 7006000000000 * p ** 2 * q * r ** 7 * s ** 3 - 1200000000000 * q * r ** 8 * s ** 3 + 18225000 * p ** 15 * s ** 4 + 1328906250 * p ** 12 * q ** 2 * s ** 4 + 24729140625 * p ** 9 * q ** 4 * s ** 4 + 169467187500 * p ** 6 * q ** 6 * s ** 4 + 413281250000 * p ** 3 * q ** 8 * s ** 4 + 223828125000 * q ** 10 * s ** 4 + 710775000 * p ** 13 * r * s ** 4 - 18611015625 * p ** 10 * q ** 2 * r * s ** 4 - 314344375000 * p ** 7 * q ** 4 * r * s ** 4 - 828439843750 * p ** 4 * q ** 6 * r * s ** 4 + 460937500000 * p * q ** 8 * r * s ** 4 - 25674975000 * p ** 11 * r ** 2 * s ** 4 - 52223515625 * p ** 8 * q ** 2 * r ** 2 * s ** 4 - 387160000000 * p ** 5 * q ** 4 * r ** 2 * s ** 4 - 4733680078125 * p ** 2 * q ** 6 * r ** 2 * s ** 4 + 343911875000 * p ** 9 * r ** 3 * s ** 4 + 3328658359375 * p ** 6 * q ** 2 * r ** 3 * s ** 4 + 16532406250000 * p ** 3 * q ** 4 * r ** 3 * s ** 4 + 5980613281250 * q ** 6 * r ** 3 * s ** 4 - 2295497500000 * p ** 7 * r ** 4 * s ** 4 - 14809820312500 * p ** 4 * q ** 2 * r ** 4 * s ** 4 - 6491406250000 * p * q ** 4 * r ** 4 * s ** 4 + 7768470000000 * p ** 5 * r ** 5 * s ** 4 + 34192562500000 * p ** 2 * q ** 2 * r ** 5 * s ** 4 - 11859000000000 * p ** 3 * r ** 6 * s ** 4 + 10530000000000 * q ** 2 * r ** 6 * s ** 4 + 6000000000000 * p * r ** 7 * s ** 4 + 11453906250 * p ** 11 * q * s ** 5 + 149765625000 * p ** 8 * q ** 3 * s ** 5 + 545537109375 * p ** 5 * q ** 5 * s ** 5 + 527343750000 * p ** 2 * q ** 7 * s ** 5 - 371313281250 * p ** 9 * q * r * s ** 5 - 3461455078125 * p ** 6 * q ** 3 * r * s ** 5 - 7920878906250 * p ** 3 * q ** 5 * r * s ** 5 - 4747314453125 * q ** 7 * r * s ** 5 + 2417815625000 * p ** 7 * q * r ** 2 * s ** 5 + 5465576171875 * p ** 4 * q ** 3 * r ** 2 * s ** 5 + 5937128906250 * p * q ** 5 * r ** 2 * s ** 5 - 10661156250000 * p ** 5 * q * r ** 3 * s ** 5 - 63574218750000 * p ** 2 * q ** 3 * r ** 3 * s ** 5 + 24059375000000 * p ** 3 * q * r ** 4 * s ** 5 - 33023437500000 * q ** 3 * r ** 4 * s ** 5 - 43125000000000 * p * q * r ** 5 * s ** 5 + 94394531250 * p ** 10 * s ** 6 + 1097167968750 * p ** 7 * q ** 2 * s ** 6 + 2829833984375 * p ** 4 * q ** 4 * s ** 6 - 1525878906250 * p * q ** 6 * s ** 6 + 2724609375 * p ** 8 * r * s ** 6 + 13998535156250 * p ** 5 * q ** 2 * r * s ** 6 + 57094482421875 * p ** 2 * q ** 4 * r * s ** 6 - 8512509765625 * p ** 6 * r ** 2 * s ** 6 - 37941406250000 * p ** 3 * q ** 2 * r ** 2 * s ** 6 + 33191894531250 * q ** 4 * r ** 2 * s ** 6 + 50534179687500 * p ** 4 * r ** 3 * s ** 6 + 156656250000000 * p * q ** 2 * r ** 3 * s ** 6 - 85023437500000 * p ** 2 * r ** 4 * s ** 6 + 10125000000000 * r ** 5 * s ** 6 - 2717285156250 * p ** 6 * q * s ** 7 - 11352539062500 * p ** 3 * q ** 3 * s ** 7 - 2593994140625 * q ** 5 * s ** 7 - 47154541015625 * p ** 4 * q * r * s ** 7 - 160644531250000 * p * q ** 3 * r * s ** 7 + 142500000000000 * p ** 2 * q * r ** 2 * s ** 7 - 26757812500000 * q * r ** 3 * s ** 7 - 4364013671875 * p ** 5 * s ** 8 - 94604492187500 * p ** 2 * q ** 2 * s ** 8 + 114379882812500 * p ** 3 * r * s ** 8 + 51116943359375 * q ** 2 * r * s ** 8 - 346435546875000 * p * r ** 2 * s ** 8 + 476837158203125 * p * q * s ** 9 - 476837158203125 * s ** 10
        o[4] = 1600 * p ** 11 * q ** 8 + 20800 * p ** 8 * q ** 10 + 45100 * p ** 5 * q ** 12 - 151200 * p ** 2 * q ** 14 - 19200 * p ** 12 * q ** 6 * r - 293200 * p ** 9 * q ** 8 * r - 794600 * p ** 6 * q ** 10 * r + 2634675 * p ** 3 * q ** 12 * r + 2640600 * q ** 14 * r + 75600 * p ** 13 * q ** 4 * r ** 2 + 1529100 * p ** 10 * q ** 6 * r ** 2 + 6233350 * p ** 7 * q ** 8 * r ** 2 - 12013350 * p ** 4 * q ** 10 * r ** 2 - 29069550 * p * q ** 12 * r ** 2 - 97200 * p ** 14 * q ** 2 * r ** 3 - 3562500 * p ** 11 * q ** 4 * r ** 3 - 26984900 * p ** 8 * q ** 6 * r ** 3 - 15900325 * p ** 5 * q ** 8 * r ** 3 + 76267100 * p ** 2 * q ** 10 * r ** 3 + 3272400 * p ** 12 * q ** 2 * r ** 4 + 59486850 * p ** 9 * q ** 4 * r ** 4 + 221270075 * p ** 6 * q ** 6 * r ** 4 + 74065250 * p ** 3 * q ** 8 * r ** 4 - 300564375 * q ** 10 * r ** 4 - 45569400 * p ** 10 * q ** 2 * r ** 5 - 438666000 * p ** 7 * q ** 4 * r ** 5 - 444821250 * p ** 4 * q ** 6 * r ** 5 + 2448256250 * p * q ** 8 * r ** 5 + 290640000 * p ** 8 * q ** 2 * r ** 6 + 855850000 * p ** 5 * q ** 4 * r ** 6 - 5741875000 * p ** 2 * q ** 6 * r ** 6 - 644000000 * p ** 6 * q ** 2 * r ** 7 + 5574000000 * p ** 3 * q ** 4 * r ** 7 + 4643000000 * q ** 6 * r ** 7 - 1696000000 * p ** 4 * q ** 2 * r ** 8 - 12660000000 * p * q ** 4 * r ** 8 + 7200000000 * p ** 2 * q ** 2 * r ** 9 + 43200 * p ** 13 * q ** 5 * s + 572000 * p ** 10 * q ** 7 * s - 59800 * p ** 7 * q ** 9 * s - 24174625 * p ** 4 * q ** 11 * s - 74587500 * p * q ** 13 * s - 324000 * p ** 14 * q ** 3 * r * s - 5531400 * p ** 11 * q ** 5 * r * s - 3712100 * p ** 8 * q ** 7 * r * s + 293009275 * p ** 5 * q ** 9 * r * s + 1115548875 * p ** 2 * q ** 11 * r * s + 583200 * p ** 15 * q * r ** 2 * s + 18343800 * p ** 12 * q ** 3 * r ** 2 * s + 77911100 * p ** 9 * q ** 5 * r ** 2 * s - 957488825 * p ** 6 * q ** 7 * r ** 2 * s - 5449661250 * p ** 3 * q ** 9 * r ** 2 * s + 960120000 * q ** 11 * r ** 2 * s - 23684400 * p ** 13 * q * r ** 3 * s - 373761900 * p ** 10 * q ** 3 * r ** 3 * s - 27944975 * p ** 7 * q ** 5 * r ** 3 * s + 10375740625 * p ** 4 * q ** 7 * r ** 3 * s - 4649093750 * p * q ** 9 * r ** 3 * s + 395816400 * p ** 11 * q * r ** 4 * s + 2910968000 * p ** 8 * q ** 3 * r ** 4 * s - 9126162500 * p ** 5 * q ** 5 * r ** 4 * s - 11696118750 * p ** 2 * q ** 7 * r ** 4 * s - 3028640000 * p ** 9 * q * r ** 5 * s - 3251550000 * p ** 6 * q ** 3 * r ** 5 * s + 47914250000 * p ** 3 * q ** 5 * r ** 5 * s - 30255625000 * q ** 7 * r ** 5 * s + 9304000000 * p ** 7 * q * r ** 6 * s - 42970000000 * p ** 4 * q ** 3 * r ** 6 * s + 31475000000 * p * q ** 5 * r ** 6 * s + 2176000000 * p ** 5 * q * r ** 7 * s + 62100000000 * p ** 2 * q ** 3 * r ** 7 * s - 43200000000 * p ** 3 * q * r ** 8 * s - 72000000000 * q ** 3 * r ** 8 * s + 291600 * p ** 15 * q ** 2 * s ** 2 + 2702700 * p ** 12 * q ** 4 * s ** 2 - 38692250 * p ** 9 * q ** 6 * s ** 2 - 538903125 * p ** 6 * q ** 8 * s ** 2 - 1613112500 * p ** 3 * q ** 10 * s ** 2 + 320625000 * q ** 12 * s ** 2 - 874800 * p ** 16 * r * s ** 2 - 14166900 * p ** 13 * q ** 2 * r * s ** 2 + 193284900 * p ** 10 * q ** 4 * r * s ** 2 + 3688520500 * p ** 7 * q ** 6 * r * s ** 2 + 11613390625 * p ** 4 * q ** 8 * r * s ** 2 - 15609881250 * p * q ** 10 * r * s ** 2 + 44031600 * p ** 14 * r ** 2 * s ** 2 + 482345550 * p ** 11 * q ** 2 * r ** 2 * s ** 2 - 2020881875 * p ** 8 * q ** 4 * r ** 2 * s ** 2 - 7407026250 * p ** 5 * q ** 6 * r ** 2 * s ** 2 + 136175750000 * p ** 2 * q ** 8 * r ** 2 * s ** 2 - 1000884600 * p ** 12 * r ** 3 * s ** 2 - 8888950000 * p ** 9 * q ** 2 * r ** 3 * s ** 2 - 30101703125 * p ** 6 * q ** 4 * r ** 3 * s ** 2 - 319761000000 * p ** 3 * q ** 6 * r ** 3 * s ** 2 + 51519218750 * q ** 8 * r ** 3 * s ** 2 + 12622395000 * p ** 10 * r ** 4 * s ** 2 + 97032450000 * p ** 7 * q ** 2 * r ** 4 * s ** 2 + 469929218750 * p ** 4 * q ** 4 * r ** 4 * s ** 2 + 291342187500 * p * q ** 6 * r ** 4 * s ** 2 - 96382000000 * p ** 8 * r ** 5 * s ** 2 - 598070000000 * p ** 5 * q ** 2 * r ** 5 * s ** 2 - 1165021875000 * p ** 2 * q ** 4 * r ** 5 * s ** 2 + 446500000000 * p ** 6 * r ** 6 * s ** 2 + 1651500000000 * p ** 3 * q ** 2 * r ** 6 * s ** 2 + 789375000000 * q ** 4 * r ** 6 * s ** 2 - 1152000000000 * p ** 4 * r ** 7 * s ** 2 - 600000000000 * p * q ** 2 * r ** 7 * s ** 2 + 1260000000000 * p ** 2 * r ** 8 * s ** 2 - 24786000 * p ** 14 * q * s ** 3 - 660487500 * p ** 11 * q ** 3 * s ** 3 - 5886356250 * p ** 8 * q ** 5 * s ** 3 - 18137187500 * p ** 5 * q ** 7 * s ** 3 - 5120546875 * p ** 2 * q ** 9 * s ** 3 + 827658000 * p ** 12 * q * r * s ** 3 + 13343062500 * p ** 9 * q ** 3 * r * s ** 3 + 39782068750 * p ** 6 * q ** 5 * r * s ** 3 - 111288437500 * p ** 3 * q ** 7 * r * s ** 3 - 15438750000 * q ** 9 * r * s ** 3 - 14540782500 * p ** 10 * q * r ** 2 * s ** 3 - 135889750000 * p ** 7 * q ** 3 * r ** 2 * s ** 3 - 176892578125 * p ** 4 * q ** 5 * r ** 2 * s ** 3 - 934462656250 * p * q ** 7 * r ** 2 * s ** 3 + 171669250000 * p ** 8 * q * r ** 3 * s ** 3 + 1164538125000 * p ** 5 * q ** 3 * r ** 3 * s ** 3 + 3192346406250 * p ** 2 * q ** 5 * r ** 3 * s ** 3 - 1295476250000 * p ** 6 * q * r ** 4 * s ** 3 - 6540712500000 * p ** 3 * q ** 3 * r ** 4 * s ** 3 - 2957828125000 * q ** 5 * r ** 4 * s ** 3 + 5366750000000 * p ** 4 * q * r ** 5 * s ** 3 + 3165000000000 * p * q ** 3 * r ** 5 * s ** 3 - 8862500000000 * p ** 2 * q * r ** 6 * s ** 3 - 1800000000000 * q * r ** 7 * s ** 3 + 236925000 * p ** 13 * s ** 4 + 8895234375 * p ** 10 * q ** 2 * s ** 4 + 106180781250 * p ** 7 * q ** 4 * s ** 4 + 474221875000 * p ** 4 * q ** 6 * s ** 4 + 616210937500 * p * q ** 8 * s ** 4 - 6995868750 * p ** 11 * r * s ** 4 - 184190625000 * p ** 8 * q ** 2 * r * s ** 4 - 1299254453125 * p ** 5 * q ** 4 * r * s ** 4 - 2475458593750 * p ** 2 * q ** 6 * r * s ** 4 + 63049218750 * p ** 9 * r ** 2 * s ** 4 + 1646791484375 * p ** 6 * q ** 2 * r ** 2 * s ** 4 + 9086886718750 * p ** 3 * q ** 4 * r ** 2 * s ** 4 + 4673421875000 * q ** 6 * r ** 2 * s ** 4 - 215665000000 * p ** 7 * r ** 3 * s ** 4 - 7864589843750 * p ** 4 * q ** 2 * r ** 3 * s ** 4 - 5987890625000 * p * q ** 4 * r ** 3 * s ** 4 + 594843750000 * p ** 5 * r ** 4 * s ** 4 + 27791171875000 * p ** 2 * q ** 2 * r ** 4 * s ** 4 - 3881250000000 * p ** 3 * r ** 5 * s ** 4 + 12203125000000 * q ** 2 * r ** 5 * s ** 4 + 10312500000000 * p * r ** 6 * s ** 4 - 34720312500 * p ** 9 * q * s ** 5 - 545126953125 * p ** 6 * q ** 3 * s ** 5 - 2176425781250 * p ** 3 * q ** 5 * s ** 5 - 2792968750000 * q ** 7 * s ** 5 - 1395703125 * p ** 7 * q * r * s ** 5 - 1957568359375 * p ** 4 * q ** 3 * r * s ** 5 + 5122636718750 * p * q ** 5 * r * s ** 5 + 858210937500 * p ** 5 * q * r ** 2 * s ** 5 - 42050097656250 * p ** 2 * q ** 3 * r ** 2 * s ** 5 + 7088281250000 * p ** 3 * q * r ** 3 * s ** 5 - 25974609375000 * q ** 3 * r ** 3 * s ** 5 - 69296875000000 * p * q * r ** 4 * s ** 5 + 384697265625 * p ** 8 * s ** 6 + 6403320312500 * p ** 5 * q ** 2 * s ** 6 + 16742675781250 * p ** 2 * q ** 4 * s ** 6 - 3467080078125 * p ** 6 * r * s ** 6 + 11009765625000 * p ** 3 * q ** 2 * r * s ** 6 + 16451660156250 * q ** 4 * r * s ** 6 + 6979003906250 * p ** 4 * r ** 2 * s ** 6 + 145403320312500 * p * q ** 2 * r ** 2 * s ** 6 + 4076171875000 * p ** 2 * r ** 3 * s ** 6 + 22265625000000 * r ** 4 * s ** 6 - 21915283203125 * p ** 4 * q * s ** 7 - 86608886718750 * p * q ** 3 * s ** 7 - 22785644531250 * p ** 2 * q * r * s ** 7 - 103466796875000 * q * r ** 2 * s ** 7 + 18798828125000 * p ** 3 * s ** 8 + 106048583984375 * q ** 2 * s ** 8 + 17761230468750 * p * r * s ** 8
        o[3] = 2800 * p ** 9 * q ** 8 + 55700 * p ** 6 * q ** 10 + 363600 * p ** 3 * q ** 12 + 777600 * q ** 14 - 27200 * p ** 10 * q ** 6 * r - 700200 * p ** 7 * q ** 8 * r - 5726550 * p ** 4 * q ** 10 * r - 15066000 * p * q ** 12 * r + 74700 * p ** 11 * q ** 4 * r ** 2 + 2859575 * p ** 8 * q ** 6 * r ** 2 + 31175725 * p ** 5 * q ** 8 * r ** 2 + 103147650 * p ** 2 * q ** 10 * r ** 2 - 40500 * p ** 12 * q ** 2 * r ** 3 - 4274400 * p ** 9 * q ** 4 * r ** 3 - 76065825 * p ** 6 * q ** 6 * r ** 3 - 365623750 * p ** 3 * q ** 8 * r ** 3 - 132264000 * q ** 10 * r ** 3 + 2192400 * p ** 10 * q ** 2 * r ** 4 + 92562500 * p ** 7 * q ** 4 * r ** 4 + 799193875 * p ** 4 * q ** 6 * r ** 4 + 1188193125 * p * q ** 8 * r ** 4 - 41231500 * p ** 8 * q ** 2 * r ** 5 - 914210000 * p ** 5 * q ** 4 * r ** 5 - 3318853125 * p ** 2 * q ** 6 * r ** 5 + 398850000 * p ** 6 * q ** 2 * r ** 6 + 3944000000 * p ** 3 * q ** 4 * r ** 6 + 2211312500 * q ** 6 * r ** 6 - 1817000000 * p ** 4 * q ** 2 * r ** 7 - 6720000000 * p * q ** 4 * r ** 7 + 3900000000 * p ** 2 * q ** 2 * r ** 8 + 75600 * p ** 11 * q ** 5 * s + 1823100 * p ** 8 * q ** 7 * s + 14534150 * p ** 5 * q ** 9 * s + 38265750 * p ** 2 * q ** 11 * s - 394200 * p ** 12 * q ** 3 * r * s - 11453850 * p ** 9 * q ** 5 * r * s - 101213000 * p ** 6 * q ** 7 * r * s - 223565625 * p ** 3 * q ** 9 * r * s + 415125000 * q ** 11 * r * s + 243000 * p ** 13 * q * r ** 2 * s + 13654575 * p ** 10 * q ** 3 * r ** 2 * s + 163811725 * p ** 7 * q ** 5 * r ** 2 * s + 173461250 * p ** 4 * q ** 7 * r ** 2 * s - 3008671875 * p * q ** 9 * r ** 2 * s - 2016900 * p ** 11 * q * r ** 3 * s - 86576250 * p ** 8 * q ** 3 * r ** 3 * s - 324146625 * p ** 5 * q ** 5 * r ** 3 * s + 3378506250 * p ** 2 * q ** 7 * r ** 3 * s - 89211000 * p ** 9 * q * r ** 4 * s - 55207500 * p ** 6 * q ** 3 * r ** 4 * s + 1493950000 * p ** 3 * q ** 5 * r ** 4 * s - 12573609375 * q ** 7 * r ** 4 * s + 1140100000 * p ** 7 * q * r ** 5 * s + 42500000 * p ** 4 * q ** 3 * r ** 5 * s + 21511250000 * p * q ** 5 * r ** 5 * s - 4058000000 * p ** 5 * q * r ** 6 * s + 6725000000 * p ** 2 * q ** 3 * r ** 6 * s - 1400000000 * p ** 3 * q * r ** 7 * s - 39000000000 * q ** 3 * r ** 7 * s + 510300 * p ** 13 * q ** 2 * s ** 2 + 4814775 * p ** 10 * q ** 4 * s ** 2 - 70265125 * p ** 7 * q ** 6 * s ** 2 - 1016484375 * p ** 4 * q ** 8 * s ** 2 - 3221100000 * p * q ** 10 * s ** 2 - 364500 * p ** 14 * r * s ** 2 + 30314250 * p ** 11 * q ** 2 * r * s ** 2 + 1106765625 * p ** 8 * q ** 4 * r * s ** 2 + 10984203125 * p ** 5 * q ** 6 * r * s ** 2 + 33905812500 * p ** 2 * q ** 8 * r * s ** 2 - 37980900 * p ** 12 * r ** 2 * s ** 2 - 2142905625 * p ** 9 * q ** 2 * r ** 2 * s ** 2 - 26896125000 * p ** 6 * q ** 4 * r ** 2 * s ** 2 - 95551328125 * p ** 3 * q ** 6 * r ** 2 * s ** 2 + 11320312500 * q ** 8 * r ** 2 * s ** 2 + 1743781500 * p ** 10 * r ** 3 * s ** 2 + 35432262500 * p ** 7 * q ** 2 * r ** 3 * s ** 2 + 177855859375 * p ** 4 * q ** 4 * r ** 3 * s ** 2 + 121260546875 * p * q ** 6 * r ** 3 * s ** 2 - 25943162500 * p ** 8 * r ** 4 * s ** 2 - 249165500000 * p ** 5 * q ** 2 * r ** 4 * s ** 2 - 461739453125 * p ** 2 * q ** 4 * r ** 4 * s ** 2 + 177823750000 * p ** 6 * r ** 5 * s ** 2 + 726225000000 * p ** 3 * q ** 2 * r ** 5 * s ** 2 + 404195312500 * q ** 4 * r ** 5 * s ** 2 - 565875000000 * p ** 4 * r ** 6 * s ** 2 - 407500000000 * p * q ** 2 * r ** 6 * s ** 2 + 682500000000 * p ** 2 * r ** 7 * s ** 2 - 59140125 * p ** 12 * q * s ** 3 - 1290515625 * p ** 9 * q ** 3 * s ** 3 - 8785071875 * p ** 6 * q ** 5 * s ** 3 - 15588281250 * p ** 3 * q ** 7 * s ** 3 + 17505000000 * q ** 9 * s ** 3 + 896062500 * p ** 10 * q * r * s ** 3 + 2589750000 * p ** 7 * q ** 3 * r * s ** 3 - 82700156250 * p ** 4 * q ** 5 * r * s ** 3 - 347683593750 * p * q ** 7 * r * s ** 3 + 17022656250 * p ** 8 * q * r ** 2 * s ** 3 + 320923593750 * p ** 5 * q ** 3 * r ** 2 * s ** 3 + 1042116875000 * p ** 2 * q ** 5 * r ** 2 * s ** 3 - 353262812500 * p ** 6 * q * r ** 3 * s ** 3 - 2212664062500 * p ** 3 * q ** 3 * r ** 3 * s ** 3 - 1252408984375 * q ** 5 * r ** 3 * s ** 3 + 1967362500000 * p ** 4 * q * r ** 4 * s ** 3 + 1583343750000 * p * q ** 3 * r ** 4 * s ** 3 - 3560625000000 * p ** 2 * q * r ** 5 * s ** 3 - 975000000000 * q * r ** 6 * s ** 3 + 462459375 * p ** 11 * s ** 4 + 14210859375 * p ** 8 * q ** 2 * s ** 4 + 99521718750 * p ** 5 * q ** 4 * s ** 4 + 114955468750 * p ** 2 * q ** 6 * s ** 4 - 17720859375 * p ** 9 * r * s ** 4 - 100320703125 * p ** 6 * q ** 2 * r * s ** 4 + 1021943359375 * p ** 3 * q ** 4 * r * s ** 4 + 1193203125000 * q ** 6 * r * s ** 4 + 171371250000 * p ** 7 * r ** 2 * s ** 4 - 1113390625000 * p ** 4 * q ** 2 * r ** 2 * s ** 4 - 1211474609375 * p * q ** 4 * r ** 2 * s ** 4 - 274056250000 * p ** 5 * r ** 3 * s ** 4 + 8285166015625 * p ** 2 * q ** 2 * r ** 3 * s ** 4 - 2079375000000 * p ** 3 * r ** 4 * s ** 4 + 5137304687500 * q ** 2 * r ** 4 * s ** 4 + 6187500000000 * p * r ** 5 * s ** 4 - 135675000000 * p ** 7 * q * s ** 5 - 1275244140625 * p ** 4 * q ** 3 * s ** 5 - 28388671875 * p * q ** 5 * s ** 5 + 1015166015625 * p ** 5 * q * r * s ** 5 - 10584423828125 * p ** 2 * q ** 3 * r * s ** 5 + 3559570312500 * p ** 3 * q * r ** 2 * s ** 5 - 6929931640625 * q ** 3 * r ** 2 * s ** 5 - 32304687500000 * p * q * r ** 3 * s ** 5 + 430576171875 * p ** 6 * s ** 6 + 9397949218750 * p ** 3 * q ** 2 * s ** 6 + 575195312500 * q ** 4 * s ** 6 - 4086425781250 * p ** 4 * r * s ** 6 + 42183837890625 * p * q ** 2 * r * s ** 6 + 8156494140625 * p ** 2 * r ** 2 * s ** 6 + 12612304687500 * r ** 3 * s ** 6 - 25513916015625 * p ** 2 * q * s ** 7 - 37017822265625 * q * r * s ** 7 + 18981933593750 * p * s ** 8
        o[2] = 1600 * p ** 10 * q ** 6 + 9200 * p ** 7 * q ** 8 - 126000 * p ** 4 * q ** 10 - 777600 * p * q ** 12 - 14400 * p ** 11 * q ** 4 * r - 119300 * p ** 8 * q ** 6 * r + 1203225 * p ** 5 * q ** 8 * r + 9412200 * p ** 2 * q ** 10 * r + 32400 * p ** 12 * q ** 2 * r ** 2 + 417950 * p ** 9 * q ** 4 * r ** 2 - 4543725 * p ** 6 * q ** 6 * r ** 2 - 49008125 * p ** 3 * q ** 8 * r ** 2 - 24192000 * q ** 10 * r ** 2 - 292050 * p ** 10 * q ** 2 * r ** 3 + 8760000 * p ** 7 * q ** 4 * r ** 3 + 137506625 * p ** 4 * q ** 6 * r ** 3 + 225438750 * p * q ** 8 * r ** 3 - 4213250 * p ** 8 * q ** 2 * r ** 4 - 173595625 * p ** 5 * q ** 4 * r ** 4 - 653003125 * p ** 2 * q ** 6 * r ** 4 + 82575000 * p ** 6 * q ** 2 * r ** 5 + 838125000 * p ** 3 * q ** 4 * r ** 5 + 578562500 * q ** 6 * r ** 5 - 421500000 * p ** 4 * q ** 2 * r ** 6 - 1796250000 * p * q ** 4 * r ** 6 + 1050000000 * p ** 2 * q ** 2 * r ** 7 + 43200 * p ** 12 * q ** 3 * s + 807300 * p ** 9 * q ** 5 * s + 5328225 * p ** 6 * q ** 7 * s + 16946250 * p ** 3 * q ** 9 * s + 29565000 * q ** 11 * s - 194400 * p ** 13 * q * r * s - 5505300 * p ** 10 * q ** 3 * r * s - 49886700 * p ** 7 * q ** 5 * r * s - 178821875 * p ** 4 * q ** 7 * r * s - 222750000 * p * q ** 9 * r * s + 6814800 * p ** 11 * q * r ** 2 * s + 120525625 * p ** 8 * q ** 3 * r ** 2 * s + 526694500 * p ** 5 * q ** 5 * r ** 2 * s + 84065625 * p ** 2 * q ** 7 * r ** 2 * s - 123670500 * p ** 9 * q * r ** 3 * s - 1106731875 * p ** 6 * q ** 3 * r ** 3 * s - 669556250 * p ** 3 * q ** 5 * r ** 3 * s - 2869265625 * q ** 7 * r ** 3 * s + 1004350000 * p ** 7 * q * r ** 4 * s + 3384375000 * p ** 4 * q ** 3 * r ** 4 * s + 5665625000 * p * q ** 5 * r ** 4 * s - 3411000000 * p ** 5 * q * r ** 5 * s - 418750000 * p ** 2 * q ** 3 * r ** 5 * s + 1700000000 * p ** 3 * q * r ** 6 * s - 10500000000 * q ** 3 * r ** 6 * s + 291600 * p ** 14 * s ** 2 + 9829350 * p ** 11 * q ** 2 * s ** 2 + 114151875 * p ** 8 * q ** 4 * s ** 2 + 522169375 * p ** 5 * q ** 6 * s ** 2 + 716906250 * p ** 2 * q ** 8 * s ** 2 - 18625950 * p ** 12 * r * s ** 2 - 387703125 * p ** 9 * q ** 2 * r * s ** 2 - 2056109375 * p ** 6 * q ** 4 * r * s ** 2 - 760203125 * p ** 3 * q ** 6 * r * s ** 2 + 3071250000 * q ** 8 * r * s ** 2 + 512419500 * p ** 10 * r ** 2 * s ** 2 + 5859053125 * p ** 7 * q ** 2 * r ** 2 * s ** 2 + 12154062500 * p ** 4 * q ** 4 * r ** 2 * s ** 2 + 15931640625 * p * q ** 6 * r ** 2 * s ** 2 - 6598393750 * p ** 8 * r ** 3 * s ** 2 - 43549625000 * p ** 5 * q ** 2 * r ** 3 * s ** 2 - 82011328125 * p ** 2 * q ** 4 * r ** 3 * s ** 2 + 43538125000 * p ** 6 * r ** 4 * s ** 2 + 160831250000 * p ** 3 * q ** 2 * r ** 4 * s ** 2 + 99070312500 * q ** 4 * r ** 4 * s ** 2 - 141812500000 * p ** 4 * r ** 5 * s ** 2 - 117500000000 * p * q ** 2 * r ** 5 * s ** 2 + 183750000000 * p ** 2 * r ** 6 * s ** 2 - 154608750 * p ** 10 * q * s ** 3 - 3309468750 * p ** 7 * q ** 3 * s ** 3 - 20834140625 * p ** 4 * q ** 5 * s ** 3 - 34731562500 * p * q ** 7 * s ** 3 + 5970375000 * p ** 8 * q * r * s ** 3 + 68533281250 * p ** 5 * q ** 3 * r * s ** 3 + 142698281250 * p ** 2 * q ** 5 * r * s ** 3 - 74509140625 * p ** 6 * q * r ** 2 * s ** 3 - 389148437500 * p ** 3 * q ** 3 * r ** 2 * s ** 3 - 270937890625 * q ** 5 * r ** 2 * s ** 3 + 366696875000 * p ** 4 * q * r ** 3 * s ** 3 + 400031250000 * p * q ** 3 * r ** 3 * s ** 3 - 735156250000 * p ** 2 * q * r ** 4 * s ** 3 - 262500000000 * q * r ** 5 * s ** 3 + 371250000 * p ** 9 * s ** 4 + 21315000000 * p ** 6 * q ** 2 * s ** 4 + 179515625000 * p ** 3 * q ** 4 * s ** 4 + 238406250000 * q ** 6 * s ** 4 - 9071015625 * p ** 7 * r * s ** 4 - 268945312500 * p ** 4 * q ** 2 * r * s ** 4 - 379785156250 * p * q ** 4 * r * s ** 4 + 140262890625 * p ** 5 * r ** 2 * s ** 4 + 1486259765625 * p ** 2 * q ** 2 * r ** 2 * s ** 4 - 806484375000 * p ** 3 * r ** 3 * s ** 4 + 1066210937500 * q ** 2 * r ** 3 * s ** 4 + 1722656250000 * p * r ** 4 * s ** 4 - 125648437500 * p ** 5 * q * s ** 5 - 1236279296875 * p ** 2 * q ** 3 * s ** 5 + 1267871093750 * p ** 3 * q * r * s ** 5 - 1044677734375 * q ** 3 * r * s ** 5 - 6630859375000 * p * q * r ** 2 * s ** 5 + 160888671875 * p ** 4 * s ** 6 + 6352294921875 * p * q ** 2 * s ** 6 - 708740234375 * p ** 2 * r * s ** 6 + 3901367187500 * r ** 2 * s ** 6 - 8050537109375 * q * s ** 7
        o[1] = 2800 * p ** 8 * q ** 6 + 41300 * p ** 5 * q ** 8 + 151200 * p ** 2 * q ** 10 - 25200 * p ** 9 * q ** 4 * r - 542600 * p ** 6 * q ** 6 * r - 3397875 * p ** 3 * q ** 8 * r - 5751000 * q ** 10 * r + 56700 * p ** 10 * q ** 2 * r ** 2 + 1972125 * p ** 7 * q ** 4 * r ** 2 + 18624250 * p ** 4 * q ** 6 * r ** 2 + 50253750 * p * q ** 8 * r ** 2 - 1701000 * p ** 8 * q ** 2 * r ** 3 - 32630625 * p ** 5 * q ** 4 * r ** 3 - 139868750 * p ** 2 * q ** 6 * r ** 3 + 18162500 * p ** 6 * q ** 2 * r ** 4 + 177125000 * p ** 3 * q ** 4 * r ** 4 + 121734375 * q ** 6 * r ** 4 - 100500000 * p ** 4 * q ** 2 * r ** 5 - 386250000 * p * q ** 4 * r ** 5 + 225000000 * p ** 2 * q ** 2 * r ** 6 + 75600 * p ** 10 * q ** 3 * s + 1708800 * p ** 7 * q ** 5 * s + 12836875 * p ** 4 * q ** 7 * s + 32062500 * p * q ** 9 * s - 340200 * p ** 11 * q * r * s - 10185750 * p ** 8 * q ** 3 * r * s - 97502750 * p ** 5 * q ** 5 * r * s - 301640625 * p ** 2 * q ** 7 * r * s + 7168500 * p ** 9 * q * r ** 2 * s + 135960625 * p ** 6 * q ** 3 * r ** 2 * s + 587471875 * p ** 3 * q ** 5 * r ** 2 * s - 384750000 * q ** 7 * r ** 2 * s - 29325000 * p ** 7 * q * r ** 3 * s - 320625000 * p ** 4 * q ** 3 * r ** 3 * s + 523437500 * p * q ** 5 * r ** 3 * s - 42000000 * p ** 5 * q * r ** 4 * s + 343750000 * p ** 2 * q ** 3 * r ** 4 * s + 150000000 * p ** 3 * q * r ** 5 * s - 2250000000 * q ** 3 * r ** 5 * s + 510300 * p ** 12 * s ** 2 + 12808125 * p ** 9 * q ** 2 * s ** 2 + 107062500 * p ** 6 * q ** 4 * s ** 2 + 270312500 * p ** 3 * q ** 6 * s ** 2 - 168750000 * q ** 8 * s ** 2 - 2551500 * p ** 10 * r * s ** 2 - 5062500 * p ** 7 * q ** 2 * r * s ** 2 + 712343750 * p ** 4 * q ** 4 * r * s ** 2 + 4788281250 * p * q ** 6 * r * s ** 2 - 256837500 * p ** 8 * r ** 2 * s ** 2 - 3574812500 * p ** 5 * q ** 2 * r ** 2 * s ** 2 - 14967968750 * p ** 2 * q ** 4 * r ** 2 * s ** 2 + 4040937500 * p ** 6 * r ** 3 * s ** 2 + 26400000000 * p ** 3 * q ** 2 * r ** 3 * s ** 2 + 17083984375 * q ** 4 * r ** 3 * s ** 2 - 21812500000 * p ** 4 * r ** 4 * s ** 2 - 24375000000 * p * q ** 2 * r ** 4 * s ** 2 + 39375000000 * p ** 2 * r ** 5 * s ** 2 - 127265625 * p ** 5 * q ** 3 * s ** 3 - 680234375 * p ** 2 * q ** 5 * s ** 3 - 2048203125 * p ** 6 * q * r * s ** 3 - 18794531250 * p ** 3 * q ** 3 * r * s ** 3 - 25050000000 * q ** 5 * r * s ** 3 + 26621875000 * p ** 4 * q * r ** 2 * s ** 3 + 37007812500 * p * q ** 3 * r ** 2 * s ** 3 - 105468750000 * p ** 2 * q * r ** 3 * s ** 3 - 56250000000 * q * r ** 4 * s ** 3 + 1124296875 * p ** 7 * s ** 4 + 9251953125 * p ** 4 * q ** 2 * s ** 4 - 8007812500 * p * q ** 4 * s ** 4 - 4004296875 * p ** 5 * r * s ** 4 + 179931640625 * p ** 2 * q ** 2 * r * s ** 4 - 75703125000 * p ** 3 * r ** 2 * s ** 4 + 133447265625 * q ** 2 * r ** 2 * s ** 4 + 363281250000 * p * r ** 3 * s ** 4 - 91552734375 * p ** 3 * q * s ** 5 - 19531250000 * q ** 3 * s ** 5 - 751953125000 * p * q * r * s ** 5 + 157958984375 * p ** 2 * s ** 6 + 748291015625 * r * s ** 6
        o[0] = -14400 * p ** 6 * q ** 6 - 212400 * p ** 3 * q ** 8 - 777600 * q ** 10 + 92100 * p ** 7 * q ** 4 * r + 1689675 * p ** 4 * q ** 6 * r + 7371000 * p * q ** 8 * r - 122850 * p ** 8 * q ** 2 * r ** 2 - 3735250 * p ** 5 * q ** 4 * r ** 2 - 22432500 * p ** 2 * q ** 6 * r ** 2 + 2298750 * p ** 6 * q ** 2 * r ** 3 + 29390625 * p ** 3 * q ** 4 * r ** 3 + 18000000 * q ** 6 * r ** 3 - 17750000 * p ** 4 * q ** 2 * r ** 4 - 62812500 * p * q ** 4 * r ** 4 + 37500000 * p ** 2 * q ** 2 * r ** 5 - 51300 * p ** 8 * q ** 3 * s - 768025 * p ** 5 * q ** 5 * s - 2801250 * p ** 2 * q ** 7 * s - 275400 * p ** 9 * q * r * s - 5479875 * p ** 6 * q ** 3 * r * s - 35538750 * p ** 3 * q ** 5 * r * s - 68850000 * q ** 7 * r * s + 12757500 * p ** 7 * q * r ** 2 * s + 133640625 * p ** 4 * q ** 3 * r ** 2 * s + 222609375 * p * q ** 5 * r ** 2 * s - 108500000 * p ** 5 * q * r ** 3 * s - 290312500 * p ** 2 * q ** 3 * r ** 3 * s + 275000000 * p ** 3 * q * r ** 4 * s - 375000000 * q ** 3 * r ** 4 * s + 1931850 * p ** 10 * s ** 2 + 40213125 * p ** 7 * q ** 2 * s ** 2 + 253921875 * p ** 4 * q ** 4 * s ** 2 + 464062500 * p * q ** 6 * s ** 2 - 71077500 * p ** 8 * r * s ** 2 - 818746875 * p ** 5 * q ** 2 * r * s ** 2 - 1882265625 * p ** 2 * q ** 4 * r * s ** 2 + 826031250 * p ** 6 * r ** 2 * s ** 2 + 4369687500 * p ** 3 * q ** 2 * r ** 2 * s ** 2 + 3107812500 * q ** 4 * r ** 2 * s ** 2 - 3943750000 * p ** 4 * r ** 3 * s ** 2 - 5000000000 * p * q ** 2 * r ** 3 * s ** 2 + 6562500000 * p ** 2 * r ** 4 * s ** 2 - 295312500 * p ** 6 * q * s ** 3 - 2938906250 * p ** 3 * q ** 3 * s ** 3 - 4848750000 * q ** 5 * s ** 3 + 3791484375 * p ** 4 * q * r * s ** 3 + 7556250000 * p * q ** 3 * r * s ** 3 - 11960937500 * p ** 2 * q * r ** 2 * s ** 3 - 9375000000 * q * r ** 3 * s ** 3 + 1668515625 * p ** 5 * s ** 4 + 20447265625 * p ** 2 * q ** 2 * s ** 4 - 21955078125 * p ** 3 * r * s ** 4 + 18984375000 * q ** 2 * r * s ** 4 + 67382812500 * p * r ** 2 * s ** 4 - 120849609375 * p * q * s ** 5 + 157226562500 * s ** 6
        return o

    @property
    def a(self):
        p, q, r, s = (self.p, self.q, self.r, self.s)
        a = [0] * 6
        a[5] = -100 * p ** 7 * q ** 7 - 2175 * p ** 4 * q ** 9 - 10500 * p * q ** 11 + 1100 * p ** 8 * q ** 5 * r + 27975 * p ** 5 * q ** 7 * r + 152950 * p ** 2 * q ** 9 * r - 4125 * p ** 9 * q ** 3 * r ** 2 - 128875 * p ** 6 * q ** 5 * r ** 2 - 830525 * p ** 3 * q ** 7 * r ** 2 + 59450 * q ** 9 * r ** 2 + 5400 * p ** 10 * q * r ** 3 + 243800 * p ** 7 * q ** 3 * r ** 3 + 2082650 * p ** 4 * q ** 5 * r ** 3 - 333925 * p * q ** 7 * r ** 3 - 139200 * p ** 8 * q * r ** 4 - 2406000 * p ** 5 * q ** 3 * r ** 4 - 122600 * p ** 2 * q ** 5 * r ** 4 + 1254400 * p ** 6 * q * r ** 5 + 3776000 * p ** 3 * q ** 3 * r ** 5 + 1832000 * q ** 5 * r ** 5 - 4736000 * p ** 4 * q * r ** 6 - 6720000 * p * q ** 3 * r ** 6 + 6400000 * p ** 2 * q * r ** 7 - 900 * p ** 9 * q ** 4 * s - 37400 * p ** 6 * q ** 6 * s - 281625 * p ** 3 * q ** 8 * s - 435000 * q ** 10 * s + 6750 * p ** 10 * q ** 2 * r * s + 322300 * p ** 7 * q ** 4 * r * s + 2718575 * p ** 4 * q ** 6 * r * s + 4214250 * p * q ** 8 * r * s - 16200 * p ** 11 * r ** 2 * s - 859275 * p ** 8 * q ** 2 * r ** 2 * s - 8925475 * p ** 5 * q ** 4 * r ** 2 * s - 14427875 * p ** 2 * q ** 6 * r ** 2 * s + 453600 * p ** 9 * r ** 3 * s + 10038400 * p ** 6 * q ** 2 * r ** 3 * s + 17397500 * p ** 3 * q ** 4 * r ** 3 * s - 11333125 * q ** 6 * r ** 3 * s - 4451200 * p ** 7 * r ** 4 * s - 15850000 * p ** 4 * q ** 2 * r ** 4 * s + 34000000 * p * q ** 4 * r ** 4 * s + 17984000 * p ** 5 * r ** 5 * s - 10000000 * p ** 2 * q ** 2 * r ** 5 * s - 25600000 * p ** 3 * r ** 6 * s - 8000000 * q ** 2 * r ** 6 * s + 6075 * p ** 11 * q * s ** 2 - 83250 * p ** 8 * q ** 3 * s ** 2 - 1282500 * p ** 5 * q ** 5 * s ** 2 - 2862500 * p ** 2 * q ** 7 * s ** 2 + 724275 * p ** 9 * q * r * s ** 2 + 9807250 * p ** 6 * q ** 3 * r * s ** 2 + 28374375 * p ** 3 * q ** 5 * r * s ** 2 + 22212500 * q ** 7 * r * s ** 2 - 8982000 * p ** 7 * q * r ** 2 * s ** 2 - 39600000 * p ** 4 * q ** 3 * r ** 2 * s ** 2 - 61746875 * p * q ** 5 * r ** 2 * s ** 2 - 1010000 * p ** 5 * q * r ** 3 * s ** 2 - 1000000 * p ** 2 * q ** 3 * r ** 3 * s ** 2 + 78000000 * p ** 3 * q * r ** 4 * s ** 2 + 30000000 * q ** 3 * r ** 4 * s ** 2 + 80000000 * p * q * r ** 5 * s ** 2 - 759375 * p ** 10 * s ** 3 - 9787500 * p ** 7 * q ** 2 * s ** 3 - 39062500 * p ** 4 * q ** 4 * s ** 3 - 52343750 * p * q ** 6 * s ** 3 + 12301875 * p ** 8 * r * s ** 3 + 98175000 * p ** 5 * q ** 2 * r * s ** 3 + 225078125 * p ** 2 * q ** 4 * r * s ** 3 - 54900000 * p ** 6 * r ** 2 * s ** 3 - 310000000 * p ** 3 * q ** 2 * r ** 2 * s ** 3 - 7890625 * q ** 4 * r ** 2 * s ** 3 + 51250000 * p ** 4 * r ** 3 * s ** 3 - 420000000 * p * q ** 2 * r ** 3 * s ** 3 + 110000000 * p ** 2 * r ** 4 * s ** 3 - 200000000 * r ** 5 * s ** 3 + 2109375 * p ** 6 * q * s ** 4 - 21093750 * p ** 3 * q ** 3 * s ** 4 - 89843750 * q ** 5 * s ** 4 + 182343750 * p ** 4 * q * r * s ** 4 + 733203125 * p * q ** 3 * r * s ** 4 - 196875000 * p ** 2 * q * r ** 2 * s ** 4 + 1125000000 * q * r ** 3 * s ** 4 - 158203125 * p ** 5 * s ** 5 - 566406250 * p ** 2 * q ** 2 * s ** 5 + 101562500 * p ** 3 * r * s ** 5 - 1669921875 * q ** 2 * r * s ** 5 + 1250000000 * p * r ** 2 * s ** 5 - 1220703125 * p * q * s ** 6 + 6103515625 * s ** 7
        a[4] = 1000 * p ** 5 * q ** 7 + 7250 * p ** 2 * q ** 9 - 10800 * p ** 6 * q ** 5 * r - 96900 * p ** 3 * q ** 7 * r - 52500 * q ** 9 * r + 37400 * p ** 7 * q ** 3 * r ** 2 + 470850 * p ** 4 * q ** 5 * r ** 2 + 640600 * p * q ** 7 * r ** 2 - 39600 * p ** 8 * q * r ** 3 - 983600 * p ** 5 * q ** 3 * r ** 3 - 2848100 * p ** 2 * q ** 5 * r ** 3 + 814400 * p ** 6 * q * r ** 4 + 6076000 * p ** 3 * q ** 3 * r ** 4 + 2308000 * q ** 5 * r ** 4 - 5024000 * p ** 4 * q * r ** 5 - 9680000 * p * q ** 3 * r ** 5 + 9600000 * p ** 2 * q * r ** 6 + 13800 * p ** 7 * q ** 4 * s + 94650 * p ** 4 * q ** 6 * s - 26500 * p * q ** 8 * s - 86400 * p ** 8 * q ** 2 * r * s - 816500 * p ** 5 * q ** 4 * r * s - 257500 * p ** 2 * q ** 6 * r * s + 91800 * p ** 9 * r ** 2 * s + 1853700 * p ** 6 * q ** 2 * r ** 2 * s + 630000 * p ** 3 * q ** 4 * r ** 2 * s - 8971250 * q ** 6 * r ** 2 * s - 2071200 * p ** 7 * r ** 3 * s - 7240000 * p ** 4 * q ** 2 * r ** 3 * s + 29375000 * p * q ** 4 * r ** 3 * s + 14416000 * p ** 5 * r ** 4 * s - 5200000 * p ** 2 * q ** 2 * r ** 4 * s - 30400000 * p ** 3 * r ** 5 * s - 12000000 * q ** 2 * r ** 5 * s + 64800 * p ** 9 * q * s ** 2 + 567000 * p ** 6 * q ** 3 * s ** 2 + 1655000 * p ** 3 * q ** 5 * s ** 2 + 6987500 * q ** 7 * s ** 2 + 337500 * p ** 7 * q * r * s ** 2 + 8462500 * p ** 4 * q ** 3 * r * s ** 2 - 5812500 * p * q ** 5 * r * s ** 2 - 24930000 * p ** 5 * q * r ** 2 * s ** 2 - 69125000 * p ** 2 * q ** 3 * r ** 2 * s ** 2 + 103500000 * p ** 3 * q * r ** 3 * s ** 2 + 30000000 * q ** 3 * r ** 3 * s ** 2 + 90000000 * p * q * r ** 4 * s ** 2 - 708750 * p ** 8 * s ** 3 - 5400000 * p ** 5 * q ** 2 * s ** 3 + 8906250 * p ** 2 * q ** 4 * s ** 3 + 18562500 * p ** 6 * r * s ** 3 - 625000 * p ** 3 * q ** 2 * r * s ** 3 + 29687500 * q ** 4 * r * s ** 3 - 75000000 * p ** 4 * r ** 2 * s ** 3 - 416250000 * p * q ** 2 * r ** 2 * s ** 3 + 60000000 * p ** 2 * r ** 3 * s ** 3 - 300000000 * r ** 4 * s ** 3 + 71718750 * p ** 4 * q * s ** 4 + 189062500 * p * q ** 3 * s ** 4 + 210937500 * p ** 2 * q * r * s ** 4 + 1187500000 * q * r ** 2 * s ** 4 - 187500000 * p ** 3 * s ** 5 - 800781250 * q ** 2 * s ** 5 - 390625000 * p * r * s ** 5
        a[3] = -500 * p ** 6 * q ** 5 - 6350 * p ** 3 * q ** 7 - 19800 * q ** 9 + 3750 * p ** 7 * q ** 3 * r + 65100 * p ** 4 * q ** 5 * r + 264950 * p * q ** 7 * r - 6750 * p ** 8 * q * r ** 2 - 209050 * p ** 5 * q ** 3 * r ** 2 - 1217250 * p ** 2 * q ** 5 * r ** 2 + 219000 * p ** 6 * q * r ** 3 + 2510000 * p ** 3 * q ** 3 * r ** 3 + 1098500 * q ** 5 * r ** 3 - 2068000 * p ** 4 * q * r ** 4 - 5060000 * p * q ** 3 * r ** 4 + 5200000 * p ** 2 * q * r ** 5 - 6750 * p ** 8 * q ** 2 * s - 96350 * p ** 5 * q ** 4 * s - 346000 * p ** 2 * q ** 6 * s + 20250 * p ** 9 * r * s + 459900 * p ** 6 * q ** 2 * r * s + 1828750 * p ** 3 * q ** 4 * r * s - 2930000 * q ** 6 * r * s - 594000 * p ** 7 * r ** 2 * s - 4301250 * p ** 4 * q ** 2 * r ** 2 * s + 10906250 * p * q ** 4 * r ** 2 * s + 5252000 * p ** 5 * r ** 3 * s - 1450000 * p ** 2 * q ** 2 * r ** 3 * s - 12800000 * p ** 3 * r ** 4 * s - 6500000 * q ** 2 * r ** 4 * s + 74250 * p ** 7 * q * s ** 2 + 1418750 * p ** 4 * q ** 3 * s ** 2 + 5956250 * p * q ** 5 * s ** 2 - 4297500 * p ** 5 * q * r * s ** 2 - 29906250 * p ** 2 * q ** 3 * r * s ** 2 + 31500000 * p ** 3 * q * r ** 2 * s ** 2 + 12500000 * q ** 3 * r ** 2 * s ** 2 + 35000000 * p * q * r ** 3 * s ** 2 + 1350000 * p ** 6 * s ** 3 + 6093750 * p ** 3 * q ** 2 * s ** 3 + 17500000 * q ** 4 * s ** 3 - 7031250 * p ** 4 * r * s ** 3 - 127812500 * p * q ** 2 * r * s ** 3 + 18750000 * p ** 2 * r ** 2 * s ** 3 - 162500000 * r ** 3 * s ** 3 + 107812500 * p ** 2 * q * s ** 4 + 460937500 * q * r * s ** 4 - 214843750 * p * s ** 5
        a[2] = 1950 * p ** 4 * q ** 5 + 14100 * p * q ** 7 - 14350 * p ** 5 * q ** 3 * r - 125600 * p ** 2 * q ** 5 * r + 27900 * p ** 6 * q * r ** 2 + 402250 * p ** 3 * q ** 3 * r ** 2 + 288250 * q ** 5 * r ** 2 - 436000 * p ** 4 * q * r ** 3 - 1345000 * p * q ** 3 * r ** 3 + 1400000 * p ** 2 * q * r ** 4 + 9450 * p ** 6 * q ** 2 * s - 1250 * p ** 3 * q ** 4 * s - 465000 * q ** 6 * s - 49950 * p ** 7 * r * s - 302500 * p ** 4 * q ** 2 * r * s + 1718750 * p * q ** 4 * r * s + 834000 * p ** 5 * r ** 2 * s + 437500 * p ** 2 * q ** 2 * r ** 2 * s - 3100000 * p ** 3 * r ** 3 * s - 1750000 * q ** 2 * r ** 3 * s - 292500 * p ** 5 * q * s ** 2 - 1937500 * p ** 2 * q ** 3 * s ** 2 + 3343750 * p ** 3 * q * r * s ** 2 + 1875000 * q ** 3 * r * s ** 2 + 8125000 * p * q * r ** 2 * s ** 2 - 1406250 * p ** 4 * s ** 3 - 12343750 * p * q ** 2 * s ** 3 + 5312500 * p ** 2 * r * s ** 3 - 43750000 * r ** 2 * s ** 3 + 74218750 * q * s ** 4
        a[1] = -300 * p ** 5 * q ** 3 - 2150 * p ** 2 * q ** 5 + 1350 * p ** 6 * q * r + 21500 * p ** 3 * q ** 3 * r + 61500 * q ** 5 * r - 42000 * p ** 4 * q * r ** 2 - 290000 * p * q ** 3 * r ** 2 + 300000 * p ** 2 * q * r ** 3 - 4050 * p ** 7 * s - 45000 * p ** 4 * q ** 2 * s - 125000 * p * q ** 4 * s + 108000 * p ** 5 * r * s + 643750 * p ** 2 * q ** 2 * r * s - 700000 * p ** 3 * r ** 2 * s - 375000 * q ** 2 * r ** 2 * s - 93750 * p ** 3 * q * s ** 2 - 312500 * q ** 3 * s ** 2 + 1875000 * p * q * r * s ** 2 - 1406250 * p ** 2 * s ** 3 - 9375000 * r * s ** 3
        a[0] = 1250 * p ** 3 * q ** 3 + 9000 * q ** 5 - 4500 * p ** 4 * q * r - 46250 * p * q ** 3 * r + 50000 * p ** 2 * q * r ** 2 + 6750 * p ** 5 * s + 43750 * p ** 2 * q ** 2 * s - 75000 * p ** 3 * r * s - 62500 * q ** 2 * r * s + 156250 * p * q * s ** 2 - 1562500 * s ** 3
        return a

    @property
    def c(self):
        p, q, r, s = (self.p, self.q, self.r, self.s)
        c = [0] * 6
        c[5] = -40 * p ** 5 * q ** 11 - 270 * p ** 2 * q ** 13 + 700 * p ** 6 * q ** 9 * r + 5165 * p ** 3 * q ** 11 * r + 540 * q ** 13 * r - 4230 * p ** 7 * q ** 7 * r ** 2 - 31845 * p ** 4 * q ** 9 * r ** 2 + 20880 * p * q ** 11 * r ** 2 + 9645 * p ** 8 * q ** 5 * r ** 3 + 57615 * p ** 5 * q ** 7 * r ** 3 - 358255 * p ** 2 * q ** 9 * r ** 3 - 1880 * p ** 9 * q ** 3 * r ** 4 + 114020 * p ** 6 * q ** 5 * r ** 4 + 2012190 * p ** 3 * q ** 7 * r ** 4 - 26855 * q ** 9 * r ** 4 - 14400 * p ** 10 * q * r ** 5 - 470400 * p ** 7 * q ** 3 * r ** 5 - 5088640 * p ** 4 * q ** 5 * r ** 5 + 920 * p * q ** 7 * r ** 5 + 332800 * p ** 8 * q * r ** 6 + 5797120 * p ** 5 * q ** 3 * r ** 6 + 1608000 * p ** 2 * q ** 5 * r ** 6 - 2611200 * p ** 6 * q * r ** 7 - 7424000 * p ** 3 * q ** 3 * r ** 7 - 2323200 * q ** 5 * r ** 7 + 8601600 * p ** 4 * q * r ** 8 + 9472000 * p * q ** 3 * r ** 8 - 10240000 * p ** 2 * q * r ** 9 - 3060 * p ** 7 * q ** 8 * s - 39085 * p ** 4 * q ** 10 * s - 132300 * p * q ** 12 * s + 36580 * p ** 8 * q ** 6 * r * s + 520185 * p ** 5 * q ** 8 * r * s + 1969860 * p ** 2 * q ** 10 * r * s - 144045 * p ** 9 * q ** 4 * r ** 2 * s - 2438425 * p ** 6 * q ** 6 * r ** 2 * s - 10809475 * p ** 3 * q ** 8 * r ** 2 * s + 518850 * q ** 10 * r ** 2 * s + 182520 * p ** 10 * q ** 2 * r ** 3 * s + 4533930 * p ** 7 * q ** 4 * r ** 3 * s + 26196770 * p ** 4 * q ** 6 * r ** 3 * s - 4542325 * p * q ** 8 * r ** 3 * s + 21600 * p ** 11 * r ** 4 * s - 2208080 * p ** 8 * q ** 2 * r ** 4 * s - 24787960 * p ** 5 * q ** 4 * r ** 4 * s + 10813900 * p ** 2 * q ** 6 * r ** 4 * s - 499200 * p ** 9 * r ** 5 * s + 3827840 * p ** 6 * q ** 2 * r ** 5 * s + 9596000 * p ** 3 * q ** 4 * r ** 5 * s + 22662000 * q ** 6 * r ** 5 * s + 3916800 * p ** 7 * r ** 6 * s - 29952000 * p ** 4 * q ** 2 * r ** 6 * s - 90800000 * p * q ** 4 * r ** 6 * s - 12902400 * p ** 5 * r ** 7 * s + 87040000 * p ** 2 * q ** 2 * r ** 7 * s + 15360000 * p ** 3 * r ** 8 * s + 12800000 * q ** 2 * r ** 8 * s - 38070 * p ** 9 * q ** 5 * s ** 2 - 566700 * p ** 6 * q ** 7 * s ** 2 - 2574375 * p ** 3 * q ** 9 * s ** 2 - 1822500 * q ** 11 * s ** 2 + 292815 * p ** 10 * q ** 3 * r * s ** 2 + 5170280 * p ** 7 * q ** 5 * r * s ** 2 + 27918125 * p ** 4 * q ** 7 * r * s ** 2 + 21997500 * p * q ** 9 * r * s ** 2 - 573480 * p ** 11 * q * r ** 2 * s ** 2 - 14566350 * p ** 8 * q ** 3 * r ** 2 * s ** 2 - 104851575 * p ** 5 * q ** 5 * r ** 2 * s ** 2 - 96448750 * p ** 2 * q ** 7 * r ** 2 * s ** 2 + 11001240 * p ** 9 * q * r ** 3 * s ** 2 + 147798600 * p ** 6 * q ** 3 * r ** 3 * s ** 2 + 158632750 * p ** 3 * q ** 5 * r ** 3 * s ** 2 - 78222500 * q ** 7 * r ** 3 * s ** 2 - 62819200 * p ** 7 * q * r ** 4 * s ** 2 - 136160000 * p ** 4 * q ** 3 * r ** 4 * s ** 2 + 317555000 * p * q ** 5 * r ** 4 * s ** 2 + 160224000 * p ** 5 * q * r ** 5 * s ** 2 - 267600000 * p ** 2 * q ** 3 * r ** 5 * s ** 2 - 153600000 * p ** 3 * q * r ** 6 * s ** 2 - 120000000 * q ** 3 * r ** 6 * s ** 2 - 32000000 * p * q * r ** 7 * s ** 2 - 127575 * p ** 11 * q ** 2 * s ** 3 - 2148750 * p ** 8 * q ** 4 * s ** 3 - 13652500 * p ** 5 * q ** 6 * s ** 3 - 19531250 * p ** 2 * q ** 8 * s ** 3 + 495720 * p ** 12 * r * s ** 3 + 11856375 * p ** 9 * q ** 2 * r * s ** 3 + 107807500 * p ** 6 * q ** 4 * r * s ** 3 + 222334375 * p ** 3 * q ** 6 * r * s ** 3 + 105062500 * q ** 8 * r * s ** 3 - 11566800 * p ** 10 * r ** 2 * s ** 3 - 216787500 * p ** 7 * q ** 2 * r ** 2 * s ** 3 - 633437500 * p ** 4 * q ** 4 * r ** 2 * s ** 3 - 504484375 * p * q ** 6 * r ** 2 * s ** 3 + 90918000 * p ** 8 * r ** 3 * s ** 3 + 567080000 * p ** 5 * q ** 2 * r ** 3 * s ** 3 + 692937500 * p ** 2 * q ** 4 * r ** 3 * s ** 3 - 326640000 * p ** 6 * r ** 4 * s ** 3 - 339000000 * p ** 3 * q ** 2 * r ** 4 * s ** 3 + 369250000 * q ** 4 * r ** 4 * s ** 3 + 560000000 * p ** 4 * r ** 5 * s ** 3 + 508000000 * p * q ** 2 * r ** 5 * s ** 3 - 480000000 * p ** 2 * r ** 6 * s ** 3 + 320000000 * r ** 7 * s ** 3 - 455625 * p ** 10 * q * s ** 4 - 27562500 * p ** 7 * q ** 3 * s ** 4 - 120593750 * p ** 4 * q ** 5 * s ** 4 - 60312500 * p * q ** 7 * s ** 4 + 110615625 * p ** 8 * q * r * s ** 4 + 662984375 * p ** 5 * q ** 3 * r * s ** 4 + 528515625 * p ** 2 * q ** 5 * r * s ** 4 - 541687500 * p ** 6 * q * r ** 2 * s ** 4 - 1262343750 * p ** 3 * q ** 3 * r ** 2 * s ** 4 - 466406250 * q ** 5 * r ** 2 * s ** 4 + 633000000 * p ** 4 * q * r ** 3 * s ** 4 - 1264375000 * p * q ** 3 * r ** 3 * s ** 4 + 1085000000 * p ** 2 * q * r ** 4 * s ** 4 - 2700000000 * q * r ** 5 * s ** 4 - 68343750 * p ** 9 * s ** 5 - 478828125 * p ** 6 * q ** 2 * s ** 5 - 355468750 * p ** 3 * q ** 4 * s ** 5 - 11718750 * q ** 6 * s ** 5 + 718031250 * p ** 7 * r * s ** 5 + 1658593750 * p ** 4 * q ** 2 * r * s ** 5 + 2212890625 * p * q ** 4 * r * s ** 5 - 2855625000 * p ** 5 * r ** 2 * s ** 5 - 4273437500 * p ** 2 * q ** 2 * r ** 2 * s ** 5 + 4537500000 * p ** 3 * r ** 3 * s ** 5 + 8031250000 * q ** 2 * r ** 3 * s ** 5 - 1750000000 * p * r ** 4 * s ** 5 + 1353515625 * p ** 5 * q * s ** 6 + 1562500000 * p ** 2 * q ** 3 * s ** 6 - 3964843750 * p ** 3 * q * r * s ** 6 - 7226562500 * q ** 3 * r * s ** 6 + 1953125000 * p * q * r ** 2 * s ** 6 - 1757812500 * p ** 4 * s ** 7 - 3173828125 * p * q ** 2 * s ** 7 + 6445312500 * p ** 2 * r * s ** 7 - 3906250000 * r ** 2 * s ** 7 + 6103515625 * q * s ** 8
        c[4] = 40 * p ** 6 * q ** 9 + 110 * p ** 3 * q ** 11 - 1080 * q ** 13 - 560 * p ** 7 * q ** 7 * r - 1780 * p ** 4 * q ** 9 * r + 17370 * p * q ** 11 * r + 2850 * p ** 8 * q ** 5 * r ** 2 + 10520 * p ** 5 * q ** 7 * r ** 2 - 115910 * p ** 2 * q ** 9 * r ** 2 - 6090 * p ** 9 * q ** 3 * r ** 3 - 25330 * p ** 6 * q ** 5 * r ** 3 + 448740 * p ** 3 * q ** 7 * r ** 3 + 128230 * q ** 9 * r ** 3 + 4320 * p ** 10 * q * r ** 4 + 16960 * p ** 7 * q ** 3 * r ** 4 - 1143600 * p ** 4 * q ** 5 * r ** 4 - 1410310 * p * q ** 7 * r ** 4 + 3840 * p ** 8 * q * r ** 5 + 1744480 * p ** 5 * q ** 3 * r ** 5 + 5619520 * p ** 2 * q ** 5 * r ** 5 - 1198080 * p ** 6 * q * r ** 6 - 10579200 * p ** 3 * q ** 3 * r ** 6 - 2940800 * q ** 5 * r ** 6 + 8294400 * p ** 4 * q * r ** 7 + 13568000 * p * q ** 3 * r ** 7 - 15360000 * p ** 2 * q * r ** 8 + 840 * p ** 8 * q ** 6 * s + 7580 * p ** 5 * q ** 8 * s + 24420 * p ** 2 * q ** 10 * s - 8100 * p ** 9 * q ** 4 * r * s - 94100 * p ** 6 * q ** 6 * r * s - 473000 * p ** 3 * q ** 8 * r * s - 473400 * q ** 10 * r * s + 22680 * p ** 10 * q ** 2 * r ** 2 * s + 374370 * p ** 7 * q ** 4 * r ** 2 * s + 2888020 * p ** 4 * q ** 6 * r ** 2 * s + 5561050 * p * q ** 8 * r ** 2 * s - 12960 * p ** 11 * r ** 3 * s - 485820 * p ** 8 * q ** 2 * r ** 3 * s - 6723440 * p ** 5 * q ** 4 * r ** 3 * s - 23561400 * p ** 2 * q ** 6 * r ** 3 * s + 190080 * p ** 9 * r ** 4 * s + 5894880 * p ** 6 * q ** 2 * r ** 4 * s + 50882000 * p ** 3 * q ** 4 * r ** 4 * s + 22411500 * q ** 6 * r ** 4 * s - 258560 * p ** 7 * r ** 5 * s - 46248000 * p ** 4 * q ** 2 * r ** 5 * s - 103800000 * p * q ** 4 * r ** 5 * s - 3737600 * p ** 5 * r ** 6 * s + 119680000 * p ** 2 * q ** 2 * r ** 6 * s + 10240000 * p ** 3 * r ** 7 * s + 19200000 * q ** 2 * r ** 7 * s + 7290 * p ** 10 * q ** 3 * s ** 2 + 117360 * p ** 7 * q ** 5 * s ** 2 + 691250 * p ** 4 * q ** 7 * s ** 2 - 198750 * p * q ** 9 * s ** 2 - 36450 * p ** 11 * q * r * s ** 2 - 854550 * p ** 8 * q ** 3 * r * s ** 2 - 7340700 * p ** 5 * q ** 5 * r * s ** 2 - 2028750 * p ** 2 * q ** 7 * r * s ** 2 + 995490 * p ** 9 * q * r ** 2 * s ** 2 + 18896600 * p ** 6 * q ** 3 * r ** 2 * s ** 2 + 5026500 * p ** 3 * q ** 5 * r ** 2 * s ** 2 - 52272500 * q ** 7 * r ** 2 * s ** 2 - 16636800 * p ** 7 * q * r ** 3 * s ** 2 - 43200000 * p ** 4 * q ** 3 * r ** 3 * s ** 2 + 223426250 * p * q ** 5 * r ** 3 * s ** 2 + 112068000 * p ** 5 * q * r ** 4 * s ** 2 - 177000000 * p ** 2 * q ** 3 * r ** 4 * s ** 2 - 244000000 * p ** 3 * q * r ** 5 * s ** 2 - 156000000 * q ** 3 * r ** 5 * s ** 2 + 43740 * p ** 12 * s ** 3 + 1032750 * p ** 9 * q ** 2 * s ** 3 + 8602500 * p ** 6 * q ** 4 * s ** 3 + 15606250 * p ** 3 * q ** 6 * s ** 3 + 39625000 * q ** 8 * s ** 3 - 1603800 * p ** 10 * r * s ** 3 - 26932500 * p ** 7 * q ** 2 * r * s ** 3 - 19562500 * p ** 4 * q ** 4 * r * s ** 3 - 152000000 * p * q ** 6 * r * s ** 3 + 25555500 * p ** 8 * r ** 2 * s ** 3 + 16230000 * p ** 5 * q ** 2 * r ** 2 * s ** 3 + 42187500 * p ** 2 * q ** 4 * r ** 2 * s ** 3 - 165660000 * p ** 6 * r ** 3 * s ** 3 + 373500000 * p ** 3 * q ** 2 * r ** 3 * s ** 3 + 332937500 * q ** 4 * r ** 3 * s ** 3 + 465000000 * p ** 4 * r ** 4 * s ** 3 + 586000000 * p * q ** 2 * r ** 4 * s ** 3 - 592000000 * p ** 2 * r ** 5 * s ** 3 + 480000000 * r ** 6 * s ** 3 - 1518750 * p ** 8 * q * s ** 4 - 62531250 * p ** 5 * q ** 3 * s ** 4 + 7656250 * p ** 2 * q ** 5 * s ** 4 + 184781250 * p ** 6 * q * r * s ** 4 - 15781250 * p ** 3 * q ** 3 * r * s ** 4 - 135156250 * q ** 5 * r * s ** 4 - 1148250000 * p ** 4 * q * r ** 2 * s ** 4 - 2121406250 * p * q ** 3 * r ** 2 * s ** 4 + 1990000000 * p ** 2 * q * r ** 3 * s ** 4 - 3150000000 * q * r ** 4 * s ** 4 - 2531250 * p ** 7 * s ** 5 + 660937500 * p ** 4 * q ** 2 * s ** 5 + 1339843750 * p * q ** 4 * s ** 5 - 33750000 * p ** 5 * r * s ** 5 - 679687500 * p ** 2 * q ** 2 * r * s ** 5 + 6250000 * p ** 3 * r ** 2 * s ** 5 + 6195312500 * q ** 2 * r ** 2 * s ** 5 + 1125000000 * p * r ** 3 * s ** 5 - 996093750 * p ** 3 * q * s ** 6 - 3125000000 * q ** 3 * s ** 6 - 3222656250 * p * q * r * s ** 6 + 1171875000 * p ** 2 * s ** 7 + 976562500 * r * s ** 7
        c[3] = 80 * p ** 4 * q ** 9 + 540 * p * q ** 11 - 600 * p ** 5 * q ** 7 * r - 4770 * p ** 2 * q ** 9 * r + 1230 * p ** 6 * q ** 5 * r ** 2 + 20900 * p ** 3 * q ** 7 * r ** 2 + 47250 * q ** 9 * r ** 2 - 710 * p ** 7 * q ** 3 * r ** 3 - 84950 * p ** 4 * q ** 5 * r ** 3 - 526310 * p * q ** 7 * r ** 3 + 720 * p ** 8 * q * r ** 4 + 216280 * p ** 5 * q ** 3 * r ** 4 + 2068020 * p ** 2 * q ** 5 * r ** 4 - 198080 * p ** 6 * q * r ** 5 - 3703200 * p ** 3 * q ** 3 * r ** 5 - 1423600 * q ** 5 * r ** 5 + 2860800 * p ** 4 * q * r ** 6 + 7056000 * p * q ** 3 * r ** 6 - 8320000 * p ** 2 * q * r ** 7 - 2720 * p ** 6 * q ** 6 * s - 46350 * p ** 3 * q ** 8 * s - 178200 * q ** 10 * s + 25740 * p ** 7 * q ** 4 * r * s + 489490 * p ** 4 * q ** 6 * r * s + 2152350 * p * q ** 8 * r * s - 61560 * p ** 8 * q ** 2 * r ** 2 * s - 1568150 * p ** 5 * q ** 4 * r ** 2 * s - 9060500 * p ** 2 * q ** 6 * r ** 2 * s + 24840 * p ** 9 * r ** 3 * s + 1692380 * p ** 6 * q ** 2 * r ** 3 * s + 18098250 * p ** 3 * q ** 4 * r ** 3 * s + 9387750 * q ** 6 * r ** 3 * s - 382560 * p ** 7 * r ** 4 * s - 16818000 * p ** 4 * q ** 2 * r ** 4 * s - 49325000 * p * q ** 4 * r ** 4 * s + 1212800 * p ** 5 * r ** 5 * s + 64840000 * p ** 2 * q ** 2 * r ** 5 * s - 320000 * p ** 3 * r ** 6 * s + 10400000 * q ** 2 * r ** 6 * s - 36450 * p ** 8 * q ** 3 * s ** 2 - 588350 * p ** 5 * q ** 5 * s ** 2 - 2156250 * p ** 2 * q ** 7 * s ** 2 + 123930 * p ** 9 * q * r * s ** 2 + 2879700 * p ** 6 * q ** 3 * r * s ** 2 + 12548000 * p ** 3 * q ** 5 * r * s ** 2 - 14445000 * q ** 7 * r * s ** 2 - 3233250 * p ** 7 * q * r ** 2 * s ** 2 - 28485000 * p ** 4 * q ** 3 * r ** 2 * s ** 2 + 72231250 * p * q ** 5 * r ** 2 * s ** 2 + 32093000 * p ** 5 * q * r ** 3 * s ** 2 - 61275000 * p ** 2 * q ** 3 * r ** 3 * s ** 2 - 107500000 * p ** 3 * q * r ** 4 * s ** 2 - 78500000 * q ** 3 * r ** 4 * s ** 2 + 22000000 * p * q * r ** 5 * s ** 2 - 72900 * p ** 10 * s ** 3 - 1215000 * p ** 7 * q ** 2 * s ** 3 - 2937500 * p ** 4 * q ** 4 * s ** 3 + 9156250 * p * q ** 6 * s ** 3 + 2612250 * p ** 8 * r * s ** 3 + 16560000 * p ** 5 * q ** 2 * r * s ** 3 - 75468750 * p ** 2 * q ** 4 * r * s ** 3 - 32737500 * p ** 6 * r ** 2 * s ** 3 + 169062500 * p ** 3 * q ** 2 * r ** 2 * s ** 3 + 121718750 * q ** 4 * r ** 2 * s ** 3 + 160250000 * p ** 4 * r ** 3 * s ** 3 + 219750000 * p * q ** 2 * r ** 3 * s ** 3 - 317000000 * p ** 2 * r ** 4 * s ** 3 + 260000000 * r ** 5 * s ** 3 + 2531250 * p ** 6 * q * s ** 4 + 22500000 * p ** 3 * q ** 3 * s ** 4 + 39843750 * q ** 5 * s ** 4 - 266343750 * p ** 4 * q * r * s ** 4 - 776406250 * p * q ** 3 * r * s ** 4 + 789062500 * p ** 2 * q * r ** 2 * s ** 4 - 1368750000 * q * r ** 3 * s ** 4 + 67500000 * p ** 5 * s ** 5 + 441406250 * p ** 2 * q ** 2 * s ** 5 - 311718750 * p ** 3 * r * s ** 5 + 1785156250 * q ** 2 * r * s ** 5 + 546875000 * p * r ** 2 * s ** 5 - 1269531250 * p * q * s ** 6 + 488281250 * s ** 7
        c[2] = 120 * p ** 5 * q ** 7 + 810 * p ** 2 * q ** 9 - 1280 * p ** 6 * q ** 5 * r - 9160 * p ** 3 * q ** 7 * r + 3780 * q ** 9 * r + 4530 * p ** 7 * q ** 3 * r ** 2 + 36640 * p ** 4 * q ** 5 * r ** 2 - 45270 * p * q ** 7 * r ** 2 - 5400 * p ** 8 * q * r ** 3 - 60920 * p ** 5 * q ** 3 * r ** 3 + 200050 * p ** 2 * q ** 5 * r ** 3 + 31200 * p ** 6 * q * r ** 4 - 476000 * p ** 3 * q ** 3 * r ** 4 - 378200 * q ** 5 * r ** 4 + 521600 * p ** 4 * q * r ** 5 + 1872000 * p * q ** 3 * r ** 5 - 2240000 * p ** 2 * q * r ** 6 + 1440 * p ** 7 * q ** 4 * s + 15310 * p ** 4 * q ** 6 * s + 59400 * p * q ** 8 * s - 9180 * p ** 8 * q ** 2 * r * s - 115240 * p ** 5 * q ** 4 * r * s - 589650 * p ** 2 * q ** 6 * r * s + 16200 * p ** 9 * r ** 2 * s + 316710 * p ** 6 * q ** 2 * r ** 2 * s + 2547750 * p ** 3 * q ** 4 * r ** 2 * s + 2178000 * q ** 6 * r ** 2 * s - 259200 * p ** 7 * r ** 3 * s - 4123000 * p ** 4 * q ** 2 * r ** 3 * s - 11700000 * p * q ** 4 * r ** 3 * s + 937600 * p ** 5 * r ** 4 * s + 16340000 * p ** 2 * q ** 2 * r ** 4 * s - 640000 * p ** 3 * r ** 5 * s + 2800000 * q ** 2 * r ** 5 * s - 2430 * p ** 9 * q * s ** 2 - 54450 * p ** 6 * q ** 3 * s ** 2 - 285500 * p ** 3 * q ** 5 * s ** 2 - 2767500 * q ** 7 * s ** 2 + 43200 * p ** 7 * q * r * s ** 2 - 916250 * p ** 4 * q ** 3 * r * s ** 2 + 14482500 * p * q ** 5 * r * s ** 2 + 4806000 * p ** 5 * q * r ** 2 * s ** 2 - 13212500 * p ** 2 * q ** 3 * r ** 2 * s ** 2 - 25400000 * p ** 3 * q * r ** 3 * s ** 2 - 18750000 * q ** 3 * r ** 3 * s ** 2 + 8000000 * p * q * r ** 4 * s ** 2 + 121500 * p ** 8 * s ** 3 + 2058750 * p ** 5 * q ** 2 * s ** 3 - 6656250 * p ** 2 * q ** 4 * s ** 3 - 6716250 * p ** 6 * r * s ** 3 + 24125000 * p ** 3 * q ** 2 * r * s ** 3 + 23875000 * q ** 4 * r * s ** 3 + 43125000 * p ** 4 * r ** 2 * s ** 3 + 45750000 * p * q ** 2 * r ** 2 * s ** 3 - 87500000 * p ** 2 * r ** 3 * s ** 3 + 70000000 * r ** 4 * s ** 3 - 44437500 * p ** 4 * q * s ** 4 - 107968750 * p * q ** 3 * s ** 4 + 159531250 * p ** 2 * q * r * s ** 4 - 284375000 * q * r ** 2 * s ** 4 + 7031250 * p ** 3 * s ** 5 + 265625000 * q ** 2 * s ** 5 + 31250000 * p * r * s ** 5
        c[1] = 160 * p ** 3 * q ** 7 + 1080 * q ** 9 - 1080 * p ** 4 * q ** 5 * r - 8730 * p * q ** 7 * r + 1510 * p ** 5 * q ** 3 * r ** 2 + 20420 * p ** 2 * q ** 5 * r ** 2 + 720 * p ** 6 * q * r ** 3 - 23200 * p ** 3 * q ** 3 * r ** 3 - 79900 * q ** 5 * r ** 3 + 35200 * p ** 4 * q * r ** 4 + 404000 * p * q ** 3 * r ** 4 - 480000 * p ** 2 * q * r ** 5 + 960 * p ** 5 * q ** 4 * s + 2850 * p ** 2 * q ** 6 * s + 540 * p ** 6 * q ** 2 * r * s + 63500 * p ** 3 * q ** 4 * r * s + 319500 * q ** 6 * r * s - 7560 * p ** 7 * r ** 2 * s - 253500 * p ** 4 * q ** 2 * r ** 2 * s - 1806250 * p * q ** 4 * r ** 2 * s + 91200 * p ** 5 * r ** 3 * s + 2600000 * p ** 2 * q ** 2 * r ** 3 * s - 80000 * p ** 3 * r ** 4 * s + 600000 * q ** 2 * r ** 4 * s - 4050 * p ** 7 * q * s ** 2 - 120000 * p ** 4 * q ** 3 * s ** 2 - 273750 * p * q ** 5 * s ** 2 + 425250 * p ** 5 * q * r * s ** 2 + 2325000 * p ** 2 * q ** 3 * r * s ** 2 - 5400000 * p ** 3 * q * r ** 2 * s ** 2 - 2875000 * q ** 3 * r ** 2 * s ** 2 + 1500000 * p * q * r ** 3 * s ** 2 - 303750 * p ** 6 * s ** 3 - 843750 * p ** 3 * q ** 2 * s ** 3 - 812500 * q ** 4 * s ** 3 + 5062500 * p ** 4 * r * s ** 3 + 13312500 * p * q ** 2 * r * s ** 3 - 14500000 * p ** 2 * r ** 2 * s ** 3 + 15000000 * r ** 3 * s ** 3 - 3750000 * p ** 2 * q * s ** 4 - 35937500 * q * r * s ** 4 + 11718750 * p * s ** 5
        c[0] = 80 * p ** 4 * q ** 5 + 540 * p * q ** 7 - 600 * p ** 5 * q ** 3 * r - 4770 * p ** 2 * q ** 5 * r + 1080 * p ** 6 * q * r ** 2 + 11200 * p ** 3 * q ** 3 * r ** 2 - 12150 * q ** 5 * r ** 2 - 4800 * p ** 4 * q * r ** 3 + 64000 * p * q ** 3 * r ** 3 - 80000 * p ** 2 * q * r ** 4 + 1080 * p ** 6 * q ** 2 * s + 13250 * p ** 3 * q ** 4 * s + 54000 * q ** 6 * s - 3240 * p ** 7 * r * s - 56250 * p ** 4 * q ** 2 * r * s - 337500 * p * q ** 4 * r * s + 43200 * p ** 5 * r ** 2 * s + 560000 * p ** 2 * q ** 2 * r ** 2 * s - 80000 * p ** 3 * r ** 3 * s + 100000 * q ** 2 * r ** 3 * s + 6750 * p ** 5 * q * s ** 2 + 225000 * p ** 2 * q ** 3 * s ** 2 - 900000 * p ** 3 * q * r * s ** 2 - 562500 * q ** 3 * r * s ** 2 + 500000 * p * q * r ** 2 * s ** 2 + 843750 * p ** 4 * s ** 3 + 1937500 * p * q ** 2 * s ** 3 - 3000000 * p ** 2 * r * s ** 3 + 2500000 * r ** 2 * s ** 3 - 5468750 * q * s ** 4
        return c

    @property
    def F(self):
        p, q, r, s = (self.p, self.q, self.r, self.s)
        F = 4 * p ** 6 * q ** 6 + 59 * p ** 3 * q ** 8 + 216 * q ** 10 - 36 * p ** 7 * q ** 4 * r - 623 * p ** 4 * q ** 6 * r - 2610 * p * q ** 8 * r + 81 * p ** 8 * q ** 2 * r ** 2 + 2015 * p ** 5 * q ** 4 * r ** 2 + 10825 * p ** 2 * q ** 6 * r ** 2 - 1800 * p ** 6 * q ** 2 * r ** 3 - 17500 * p ** 3 * q ** 4 * r ** 3 + 625 * q ** 6 * r ** 3 + 10000 * p ** 4 * q ** 2 * r ** 4 + 108 * p ** 8 * q ** 3 * s + 1584 * p ** 5 * q ** 5 * s + 5700 * p ** 2 * q ** 7 * s - 486 * p ** 9 * q * r * s - 9720 * p ** 6 * q ** 3 * r * s - 45050 * p ** 3 * q ** 5 * r * s - 9000 * q ** 7 * r * s + 10800 * p ** 7 * q * r ** 2 * s + 92500 * p ** 4 * q ** 3 * r ** 2 * s + 32500 * p * q ** 5 * r ** 2 * s - 60000 * p ** 5 * q * r ** 3 * s - 50000 * p ** 2 * q ** 3 * r ** 3 * s + 729 * p ** 10 * s ** 2 + 12150 * p ** 7 * q ** 2 * s ** 2 + 60000 * p ** 4 * q ** 4 * s ** 2 + 93750 * p * q ** 6 * s ** 2 - 18225 * p ** 8 * r * s ** 2 - 175500 * p ** 5 * q ** 2 * r * s ** 2 - 478125 * p ** 2 * q ** 4 * r * s ** 2 + 135000 * p ** 6 * r ** 2 * s ** 2 + 850000 * p ** 3 * q ** 2 * r ** 2 * s ** 2 + 15625 * q ** 4 * r ** 2 * s ** 2 - 250000 * p ** 4 * r ** 3 * s ** 2 + 225000 * p ** 3 * q ** 3 * s ** 3 + 175000 * q ** 5 * s ** 3 - 1012500 * p ** 4 * q * r * s ** 3 - 1187500 * p * q ** 3 * r * s ** 3 + 1250000 * p ** 2 * q * r ** 2 * s ** 3 + 928125 * p ** 5 * s ** 4 + 1875000 * p ** 2 * q ** 2 * s ** 4 - 2812500 * p ** 3 * r * s ** 4 - 390625 * q ** 2 * r * s ** 4 - 9765625 * s ** 6
        return F

    def l0(self, theta):
        F = self.F
        a = self.a
        l0 = Poly(a, x).eval(theta) / F
        return l0

    def T(self, theta, d):
        F = self.F
        T = [0] * 5
        b = self.b
        T[1] = -Poly(b[1], x).eval(theta) / (2 * F)
        T[2] = Poly(b[2], x).eval(theta) / (2 * d * F)
        T[3] = Poly(b[3], x).eval(theta) / (2 * F)
        T[4] = Poly(b[4], x).eval(theta) / (2 * d * F)
        return T

    def order(self, theta, d):
        F = self.F
        o = self.o
        order = Poly(o, x).eval(theta) / (d * F)
        return N(order)

    def uv(self, theta, d):
        c = self.c
        u = self.q * Rational(-25, 2)
        v = Poly(c, x).eval(theta) / (2 * d * self.F)
        return (N(u), N(v))

    @property
    def zeta(self):
        return [self.zeta1, self.zeta2, self.zeta3, self.zeta4]
#: sympy.polys.polytools
from sympy.polys.polyclasses import DMP as DMP
from sympy.core.symbol import Dummy as Dummy
from sympy.polys.polytools import Poly
from sympy.polys.polytools import PurePoly
from sympy.polys.constructor import construct_domain as construct_domain
from sympy.polys.polytools import poly
def named_poly(n, f, K, name, x, polys):
    if n < 0:
        raise ValueError('Cannot generate %s of index %s' % (name, n))
    head, tail = (x[0], x[1:])
    if K is None:
        K, tail = construct_domain(tail, field=True)
    poly = DMP(f(int(n), *tail, K), K)
    if head is None:
        poly = PurePoly.new(poly, Dummy('x'))
    else:
        poly = Poly.new(poly, head)
    return poly if polys else poly.as_expr()
#: sympy.polys.polyutils
from sympy.core.add import Add as Add
from sympy.core.mul import Mul as Mul
from sympy.core.power import Pow as Pow
def expr_from_dict(rep, *gens):
    result = []
    for monom, coeff in rep.items():
        term = [coeff]
        for g, m in zip(gens, monom):
            if m:
                term.append(Pow(g, m))
        result.append(Mul(*term))
    return Add(*result)
#: sympy.polys.ring_series
from sympy.core.expr import Expr as Expr
from sympy.core.function import Function as Function
from sympy.polys.ring_series import QQ
from sympy.core.numbers import Rational as Rational
from sympy.polys.ring_series import _convert_func
from sympy.functions.elementary.integers import ceiling as ceiling
from sympy.polys.ring_series import igcd
from sympy.polys.ring_series import pow_xin
from sympy.polys.ring_series import rs_pow
from sympy.polys.ring_series import rs_trunc
from sympy.polys.rings import sring as sring
def rs_puiseux2(f, p, q, x, prec):
    index = p.ring.gens.index(x)
    n = 1
    for k in p:
        power = k[index]
        if isinstance(power, Rational):
            num, den = power.as_numer_denom()
            n = n * den // igcd(n, den)
        elif power != int(power):
            den = power.denominator
            n = n * den // igcd(n, den)
    if n != 1:
        p1 = pow_xin(p, index, n)
        r = f(p1, q, x, prec * n)
        n1 = QQ(1, n)
        r = pow_xin(r, index, n1)
    else:
        r = f(p, q, x, prec)
    return r
def rs_min_pow(expr, series_rs, a):
    series = 0
    n = 2
    while series == 0:
        series = _rs_series(expr, series_rs, a, n)
        n *= 2
    R = series.ring
    a = R(a)
    i = R.gens.index(a)
    return min(series, key=lambda t: t[i])[i]
def _rs_series(expr, series_rs, a, prec):
    args = expr.args
    R = series_rs.ring
    if not any((arg.has(Function) for arg in args)) and (not expr.is_Function):
        return series_rs
    if not expr.has(a):
        return series_rs
    elif expr.is_Function:
        arg = args[0]
        if len(args) > 1:
            raise NotImplementedError
        R1, series = sring(arg, domain=QQ, expand=False, series=True)
        series_inner = _rs_series(arg, series, a, prec)
        R = R.compose(R1).compose(series_inner.ring)
        series_inner = series_inner.set_ring(R)
        series = eval(_convert_func[str(expr.func)])(series_inner, R(a), prec)
        return series
    elif expr.is_Mul:
        n = len(args)
        for arg in args:
            if not arg.is_Number:
                R1, _ = sring(arg, expand=False, series=True)
                R = R.compose(R1)
        min_pows = list(map(rs_min_pow, args, [R(arg) for arg in args], [a] * len(args)))
        sum_pows = sum(min_pows)
        series = R(1)
        for i in range(n):
            _series = _rs_series(args[i], R(args[i]), a, ceiling(prec - sum_pows + min_pows[i]))
            R = R.compose(_series.ring)
            _series = _series.set_ring(R)
            series = series.set_ring(R)
            series *= _series
        series = rs_trunc(series, R(a), prec)
        return series
    elif expr.is_Add:
        n = len(args)
        series = R(0)
        for i in range(n):
            _series = _rs_series(args[i], R(args[i]), a, prec)
            R = R.compose(_series.ring)
            _series = _series.set_ring(R)
            series = series.set_ring(R)
            series += _series
        return series
    elif expr.is_Pow:
        R1, _ = sring(expr.base, domain=QQ, expand=False, series=True)
        R = R.compose(R1)
        series_inner = _rs_series(expr.base, R(expr.base), a, prec)
        return rs_pow(series_inner, expr.exp, series_inner.ring(a), prec)
    elif isinstance(expr, Expr) and expr.is_constant():
        return sring(expr, domain=QQ, expand=False, series=True)[1]
    else:
        raise NotImplementedError
#: sympy.polys.rings
from sympy.polys.rings import ring
def PolyElement__new(self, init):
    return self.__class__(self.ring, init)
def PolyElement__str(self, printer, precedence, exp_pattern, mul_symbol):
    if not self:
        return printer._print(self.ring.domain.zero)
    prec_mul = precedence['Mul']
    prec_atom = precedence['Atom']
    ring = self.ring
    symbols = ring.symbols
    ngens = ring.ngens
    zm = ring.zero_monom
    sexpvs = []
    for expv, coeff in self.terms():
        negative = ring.domain.is_negative(coeff)
        sign = ' - ' if negative else ' + '
        sexpvs.append(sign)
        if expv == zm:
            scoeff = printer._print(coeff)
            if negative and scoeff.startswith('-'):
                scoeff = scoeff[1:]
        else:
            if negative:
                coeff = -coeff
            if coeff != self.ring.domain.one:
                scoeff = printer.parenthesize(coeff, prec_mul, strict=True)
            else:
                scoeff = ''
        sexpv = []
        for i in range(ngens):
            exp = expv[i]
            if not exp:
                continue
            symbol = printer.parenthesize(symbols[i], prec_atom, strict=True)
            if exp != 1:
                if exp != int(exp) or exp < 0:
                    sexp = printer.parenthesize(exp, prec_atom, strict=False)
                else:
                    sexp = exp
                sexpv.append(exp_pattern % (symbol, sexp))
            else:
                sexpv.append('%s' % symbol)
        if scoeff:
            sexpv = [scoeff] + sexpv
        sexpvs.append(mul_symbol.join(sexpv))
    if sexpvs[0] in [' + ', ' - ']:
        head = sexpvs.pop(0)
        if head == ' - ':
            sexpvs.insert(0, '-')
    return ''.join(sexpvs)
#: sympy.polys.rootisolation
from sympy.polys.polyerrors import RefinementFailed as RefinementFailed
from sympy.polys.rootisolation import dup_inner_refine_real_root
from sympy.polys.densetools import dup_sign_variations as dup_sign_variations
from sympy.polys.densebasic import dup_strip as dup_strip
from sympy.polys.densetools import dup_transform as dup_transform
def _mobius_from_interval(I, field):
    s, t = I
    a, c = (field.numer(s), field.denom(s))
    b, d = (field.numer(t), field.denom(t))
    return (a, b, c, d)
def dup_outer_refine_real_root(f, s, t, K, eps=None, steps=None, disjoint=None, fast=False):
    a, b, c, d = _mobius_from_interval((s, t), K.get_field())
    f = dup_transform(f, dup_strip([a, b]), dup_strip([c, d]), K)
    if dup_sign_variations(f, K) != 1:
        raise RefinementFailed('there should be exactly one root in (%s, %s) interval' % (s, t))
    return dup_inner_refine_real_root(f, (a, b, c, d), K, eps=eps, steps=steps, disjoint=disjoint, fast=fast)
#: sympy.polys.solvers
from sympy.core.numbers import Integer as Integer
from sympy.matrices.dense import MutableDenseMatrix as MutableDenseMatrix
from sympy.polys.solvers import QQ
from sympy.core.numbers import Rational as Rational
from sympy.polys.solvers import ZZ
from sympy.core.sympify import sympify as sympify
from sympy.utilities.exceptions import sympy_deprecation_warning as sympy_deprecation_warning
class RawMatrix(MutableDenseMatrix):
    _sympify = staticmethod(lambda x, *args, **kwargs: x)

    def __init__(self, *args, **kwargs):
        sympy_deprecation_warning('\n            The RawMatrix class is deprecated. Use either DomainMatrix or\n            Matrix instead.\n            ', deprecated_since_version='1.9', active_deprecations_target='deprecated-rawmatrix')
        domain = ZZ
        for i in range(self.rows):
            for j in range(self.cols):
                val = self[i, j]
                if getattr(val, 'is_Poly', False):
                    K = val.domain[val.gens]
                    val_sympy = val.as_expr()
                elif hasattr(val, 'parent'):
                    K = val.parent()
                    val_sympy = K.to_sympy(val)
                elif isinstance(val, (int, Integer)):
                    K = ZZ
                    val_sympy = sympify(val)
                elif isinstance(val, Rational):
                    K = QQ
                    val_sympy = val
                else:
                    for K in (ZZ, QQ):
                        if K.of_type(val):
                            val_sympy = K.to_sympy(val)
                            break
                    else:
                        raise TypeError
                domain = domain.unify(K)
                self[i, j] = val_sympy
        self.ring = domain
#: sympy.polys.sqfreetools
from sympy.polys.densebasic import dup_convert as dup_convert
from sympy.polys.densebasic import dup_degree as dup_degree
from sympy.polys.galoistools import gf_sqf_list as gf_sqf_list
from sympy.polys.galoistools import gf_sqf_part as gf_sqf_part
def _dup_check_degrees(f, result):
    deg = sum((k * dup_degree(fac) for fac, k in result))
    assert deg == dup_degree(f)
def dup_gf_sqf_part(f, K):
    f = dup_convert(f, K, K.dom)
    g = gf_sqf_part(f, K.mod, K.dom)
    return dup_convert(g, K.dom, K)
def dmp_gf_sqf_part(f, u, K):
    raise NotImplementedError('multivariate polynomials over finite fields')
def dup_gf_sqf_list(f, K, all=False):
    f_orig = f
    f = dup_convert(f, K, K.dom)
    coeff, factors = gf_sqf_list(f, K.mod, K.dom, all=all)
    for i, (f, k) in enumerate(factors):
        factors[i] = (dup_convert(f, K.dom, K), k)
    _dup_check_degrees(f_orig, factors)
    return (K.convert(coeff, K.dom), factors)
def dmp_gf_sqf_list(f, u, K, all=False):
    raise NotImplementedError('multivariate polynomials over finite fields')
#: sympy.polys.subresultants_qq_zz
from sympy.polys.polytools import Poly as Poly
from sympy.polys.subresultants_qq_zz import rotate_r
from sympy.matrices.dense import zeros as zeros
def correct_sign(deg_f, deg_g, s1, rdel, cdel):
    M = s1[:, :]
    for i in range(M.rows - deg_f - 1, M.rows - deg_f - rdel - 1, -1):
        M.row_del(i)
    for i in range(M.rows - 1, M.rows - rdel - 1, -1):
        M.row_del(i)
    for i in range(cdel):
        M.col_del(M.rows - 1)
    Md = M[:, 0:M.rows]
    return Md.det()
def row2poly(row, deg, x):
    k = 0
    poly = []
    leng = len(row)
    while row[k] == 0:
        k = k + 1
    for j in range(deg + 1):
        if k + j <= leng:
            poly.append(row[k + j])
    return Poly(poly, x)
def create_ma(deg_f, deg_g, row1, row2, col_num):
    if deg_g - deg_f >= 1:
        print('Reverse degrees')
        return
    m = zeros(deg_f - deg_g + 2, col_num)
    for i in range(deg_f - deg_g + 1):
        m[i, :] = rotate_r(row1, i)
    m[deg_f - deg_g + 1, :] = row2
    return m
def find_degree(M, deg_f):
    j = deg_f
    for i in range(0, M.cols):
        if M[M.rows - 1, i] == 0:
            j = j - 1
        else:
            return max(j, 0)
def final_touches(s2, r, deg_g):
    R = s2.row(r - 1)
    for i in range(s2.cols):
        if R[0, i] == 0:
            continue
        else:
            break
    mr = s2.cols - (i + deg_g + 1)
    i = 0
    while mr != 0 and r + i < s2.rows:
        s2[r + i, :] = rotate_r(R, i + 1)
        i += 1
        mr -= 1
    return s2
#: sympy.printing.codeprinter
from functools import wraps as wraps
class requires:

    def __init__(self, **kwargs):
        self._req = kwargs

    def __call__(self, method):

        def _method_wrapper(self_, *args, **kwargs):
            for k, v in self._req.items():
                getattr(self_, k).update(v)
            return method(self_, *args, **kwargs)
        return wraps(method)(_method_wrapper)
#: sympy.printing.pretty.pretty_symbology
from sympy.printing.pretty.pretty_symbology import unicode_warnings
import unicodedata as unicodedata
def U(name):
    try:
        return unicodedata.lookup(name)
    except KeyError:
        global unicode_warnings
        unicode_warnings += "No '%s' in unicodedata\n" % name
        return None
#: sympy.printing.printer
from contextlib import contextmanager as contextmanager
import inspect as inspect
import sys as sys
from functools import update_wrapper as update_wrapper
@contextmanager
def printer_context(printer, **kwargs):
    original = printer._context.copy()
    try:
        printer._context.update(kwargs)
        yield
    finally:
        printer._context = original
class _PrintFunction:

    def __init__(self, f, print_cls):
        params = list(inspect.signature(f).parameters.values())
        assert params.pop(-1).kind == inspect.Parameter.VAR_KEYWORD
        self.__other_params = params
        self.__print_cls = print_cls
        update_wrapper(self, f)

    def __reduce__(self):
        return self.__wrapped__.__qualname__

    def __call__(self, *args, **kwargs):
        return self.__wrapped__(*args, **kwargs)

    @property
    def __signature__(self):
        settings = self.__print_cls._get_initial_settings()
        return inspect.Signature(parameters=self.__other_params + [inspect.Parameter(k, inspect.Parameter.KEYWORD_ONLY, default=v) for k, v in settings.items()], return_annotation=self.__wrapped__.__annotations__.get('return', inspect.Signature.empty))
def print_function(print_cls):

    def decorator(f):
        if sys.version_info < (3, 9):
            cls = type(f'{f.__qualname__}_PrintFunction', (_PrintFunction,), {'__doc__': f.__doc__})
        else:
            cls = _PrintFunction
        return cls(f, print_cls)
    return decorator
#: sympy.series.fourier
from sympy.series.fourier import S
from sympy.series.sequences import SeqFormula as SeqFormula
from sympy.functions.elementary.trigonometric import cos as cos
from sympy.series.fourier import oo
from sympy.series.fourier import pi
from sympy.functions.elementary.trigonometric import sin as sin
def fourier_cos_seq(func, limits, n):
    from sympy.integrals import integrate
    x, L = (limits[0], limits[2] - limits[1])
    cos_term = cos(2 * n * pi * x / L)
    formula = 2 * cos_term * integrate(func * cos_term, limits) / L
    a0 = formula.subs(n, S.Zero) / 2
    return (a0, SeqFormula(2 * cos_term * integrate(func * cos_term, limits) / L, (n, 1, oo)))
def fourier_sin_seq(func, limits, n):
    from sympy.integrals import integrate
    x, L = (limits[0], limits[2] - limits[1])
    sin_term = sin(2 * n * pi * x / L)
    return SeqFormula(2 * sin_term * integrate(func * sin_term, limits) / L, (n, 1, oo))
#: sympy.series.gruntz
from sympy.core.symbol import Dummy as Dummy
from sympy.series.gruntz import compare
from sympy.series.gruntz import reduce
class SubsSet(dict):

    def __init__(self):
        self.rewrites = {}

    def __repr__(self):
        return super().__repr__() + ', ' + self.rewrites.__repr__()

    def __getitem__(self, key):
        if key not in self:
            self[key] = Dummy()
        return dict.__getitem__(self, key)

    def do_subs(self, e):
        for expr, var in self.items():
            e = e.xreplace({var: expr})
        return e

    def meets(self, s2):
        return set(self.keys()).intersection(list(s2.keys())) != set()

    def union(self, s2, exps=None):
        res = self.copy()
        tr = {}
        for expr, var in s2.items():
            if expr in self:
                if exps:
                    exps = exps.xreplace({var: res[expr]})
                tr[var] = res[expr]
            else:
                res[expr] = var
        for var, rewr in s2.rewrites.items():
            res.rewrites[var] = rewr.xreplace(tr)
        return (res, exps)

    def copy(self):
        r = SubsSet()
        r.rewrites = self.rewrites.copy()
        for expr, var in self.items():
            r[expr] = var
        return r
def mrv_max3(f, expsf, g, expsg, union, expsboth, x):
    if not isinstance(f, SubsSet):
        raise TypeError('f should be an instance of SubsSet')
    if not isinstance(g, SubsSet):
        raise TypeError('g should be an instance of SubsSet')
    if f == SubsSet():
        return (g, expsg)
    elif g == SubsSet():
        return (f, expsf)
    elif f.meets(g):
        return (union, expsboth)
    c = compare(list(f.keys())[0], list(g.keys())[0], x)
    if c == '>':
        return (f, expsf)
    elif c == '<':
        return (g, expsg)
    else:
        if c != '=':
            raise ValueError('c should be =')
        return (union, expsboth)
def mrv_max1(f, g, exps, x):
    u, b = f.union(g, exps)
    return mrv_max3(f, g.do_subs(exps), g, f.do_subs(exps), u, b, x)
def build_expression_tree(Omega, rewrites):

    class Node:

        def __init__(self):
            self.before = []
            self.expr = None
            self.var = None

        def ht(self):
            return reduce(lambda x, y: x + y, [x.ht() for x in self.before], 1)
    nodes = {}
    for expr, v in Omega:
        n = Node()
        n.var = v
        n.expr = expr
        nodes[v] = n
    for _, v in Omega:
        if v in rewrites:
            n = nodes[v]
            r = rewrites[v]
            for _, v2 in Omega:
                if r.has(v2):
                    n.before.append(nodes[v2])
    return nodes
#: sympy.series.sequences
from sympy.series.sequences import SeqAdd
from sympy.series.sequences import SeqFormula
from sympy.series.sequences import SeqMul
from sympy.series.sequences import SeqPer
from sympy.polys.polytools import lcm as lcm
def SeqAdd__static__reduce(args):
    new_args = True
    while new_args:
        for id1, s in enumerate(args):
            new_args = False
            for id2, t in enumerate(args):
                if id1 == id2:
                    continue
                new_seq = s._add(t)
                if new_seq is not None:
                    new_args = [a for a in args if a not in (s, t)]
                    new_args.append(new_seq)
                    break
            if new_args:
                args = new_args
                break
    if len(args) == 1:
        return args.pop()
    else:
        return SeqAdd(args, evaluate=False)
def SeqFormula___add(self, other):
    if isinstance(other, SeqFormula):
        form1, v1 = (self.formula, self.variables[0])
        form2, v2 = (other.formula, other.variables[0])
        formula = form1 + form2.subs(v2, v1)
        start, stop = self._intersect_interval(other)
        return SeqFormula(formula, (v1, start, stop))
def SeqFormula___mul(self, other):
    if isinstance(other, SeqFormula):
        form1, v1 = (self.formula, self.variables[0])
        form2, v2 = (other.formula, other.variables[0])
        formula = form1 * form2.subs(v2, v1)
        start, stop = self._intersect_interval(other)
        return SeqFormula(formula, (v1, start, stop))
def SeqMul__static__reduce(args):
    new_args = True
    while new_args:
        for id1, s in enumerate(args):
            new_args = False
            for id2, t in enumerate(args):
                if id1 == id2:
                    continue
                new_seq = s._mul(t)
                if new_seq is not None:
                    new_args = [a for a in args if a not in (s, t)]
                    new_args.append(new_seq)
                    break
            if new_args:
                args = new_args
                break
    if len(args) == 1:
        return args.pop()
    else:
        return SeqMul(args, evaluate=False)
def SeqPer___add(self, other):
    if isinstance(other, SeqPer):
        per1, lper1 = (self.periodical, self.period)
        per2, lper2 = (other.periodical, other.period)
        per_length = lcm(lper1, lper2)
        new_per = []
        for x in range(per_length):
            ele1 = per1[x % lper1]
            ele2 = per2[x % lper2]
            new_per.append(ele1 + ele2)
        start, stop = self._intersect_interval(other)
        return SeqPer(new_per, (self.variables[0], start, stop))
def SeqPer___mul(self, other):
    if isinstance(other, SeqPer):
        per1, lper1 = (self.periodical, self.period)
        per2, lper2 = (other.periodical, other.period)
        per_length = lcm(lper1, lper2)
        new_per = []
        for x in range(per_length):
            ele1 = per1[x % lper1]
            ele2 = per2[x % lper2]
            new_per.append(ele1 * ele2)
        start, stop = self._intersect_interval(other)
        return SeqPer(new_per, (self.variables[0], start, stop))
#: sympy.sets.sets
from sympy.core.symbol import Dummy as Dummy
from sympy.functions.elementary.exponential import exp as exp
from sympy.functions.elementary.exponential import log as log
from mpmath import mpf as mpf
from sympy.sets.sets import mpi
def is_function_invertible_in_set(func, setv):
    if func in (exp, log):
        return True
    u = Dummy('u')
    fdiff = func(u).diff(u)
    if (fdiff > 0) == True or (fdiff < 0) == True:
        return True
    return None
def Interval__to_mpi(self, prec=53):
    return mpi(mpf(self.start._eval_evalf(prec)), mpf(self.end._eval_evalf(prec)))
#: sympy.simplify.cse_main
from sympy.core.containers import OrderedSet as OrderedSet
from collections import defaultdict as defaultdict
class FuncArgTracker:

    def __init__(self, funcs):
        self.value_numbers = {}
        self.value_number_to_value = []
        self.arg_to_funcset = []
        self.func_to_argset = []
        for func_i, func in enumerate(funcs):
            func_argset = OrderedSet()
            for func_arg in func.args:
                arg_number = self.get_or_add_value_number(func_arg)
                func_argset.add(arg_number)
                self.arg_to_funcset[arg_number].add(func_i)
            self.func_to_argset.append(func_argset)

    def get_args_in_value_order(self, argset):
        return [self.value_number_to_value[argn] for argn in sorted(argset)]

    def get_or_add_value_number(self, value):
        nvalues = len(self.value_numbers)
        value_number = self.value_numbers.setdefault(value, nvalues)
        if value_number == nvalues:
            self.value_number_to_value.append(value)
            self.arg_to_funcset.append(OrderedSet())
        return value_number

    def stop_arg_tracking(self, func_i):
        for arg in self.func_to_argset[func_i]:
            self.arg_to_funcset[arg].remove(func_i)

    def get_common_arg_candidates(self, argset, min_func_i=0):
        count_map = defaultdict(lambda: 0)
        if not argset:
            return count_map
        funcsets = [self.arg_to_funcset[arg] for arg in argset]
        largest_funcset = max(funcsets, key=len)
        for funcset in funcsets:
            if largest_funcset is funcset:
                continue
            for func_i in funcset:
                if func_i >= min_func_i:
                    count_map[func_i] += 1
        smaller_funcs_container, larger_funcs_container = sorted([largest_funcset, count_map], key=len)
        for func_i in smaller_funcs_container:
            if count_map[func_i] < 1:
                continue
            if func_i in larger_funcs_container:
                count_map[func_i] += 1
        return {k: v for k, v in count_map.items() if v >= 2}

    def get_subset_candidates(self, argset, restrict_to_funcset=None):
        iarg = iter(argset)
        indices = OrderedSet((fi for fi in self.arg_to_funcset[next(iarg)]))
        if restrict_to_funcset is not None:
            indices &= restrict_to_funcset
        for arg in iarg:
            indices &= self.arg_to_funcset[arg]
        return indices

    def update_func_argset(self, func_i, new_argset):
        new_args = OrderedSet(new_argset)
        old_args = self.func_to_argset[func_i]
        for deleted_arg in old_args - new_args:
            self.arg_to_funcset[deleted_arg].remove(func_i)
        for added_arg in new_args - old_args:
            self.arg_to_funcset[added_arg].add(func_i)
        self.func_to_argset[func_i].clear()
        self.func_to_argset[func_i].update(new_args)
#: sympy.simplify.hyperexpand
from sympy.functions.special.error_functions import Chi as Chi
from sympy.functions.special.error_functions import Ci as Ci
from sympy.core.symbol import Dummy as Dummy
from sympy.functions.special.error_functions import Ei as Ei
from sympy.simplify.hyperexpand import EulerGamma
from sympy.simplify.hyperexpand import Formula
from sympy.simplify.hyperexpand import G_Function
from sympy.functions.special.hyper import HyperRep_asin1 as HyperRep_asin1
from sympy.functions.special.hyper import HyperRep_asin2 as HyperRep_asin2
from sympy.functions.special.hyper import HyperRep_atanh as HyperRep_atanh
from sympy.functions.special.hyper import HyperRep_cosasin as HyperRep_cosasin
from sympy.functions.special.hyper import HyperRep_log1 as HyperRep_log1
from sympy.functions.special.hyper import HyperRep_log2 as HyperRep_log2
from sympy.functions.special.hyper import HyperRep_power1 as HyperRep_power1
from sympy.functions.special.hyper import HyperRep_power2 as HyperRep_power2
from sympy.functions.special.hyper import HyperRep_sinasin as HyperRep_sinasin
from sympy.functions.special.hyper import HyperRep_sqrts1 as HyperRep_sqrts1
from sympy.functions.special.hyper import HyperRep_sqrts2 as HyperRep_sqrts2
from sympy.simplify.hyperexpand import Hyper_Function
from sympy.simplify.hyperexpand import I
from sympy.matrices.dense import MutableDenseMatrix as Matrix
from sympy.core.numbers import Rational as Rational
from sympy.simplify.hyperexpand import S
from sympy.simplify.hyperexpand import SYMPY_DEBUG
from sympy.functions.special.error_functions import Shi as Shi
from sympy.functions.special.error_functions import Si as Si
from sympy.core.containers import Tuple as Tuple
from sympy.simplify.hyperexpand import _mod1
from sympy.functions.special.bessel import besseli as besseli
from sympy.functions.special.bessel import besselj as besselj
from sympy.functions.elementary.trigonometric import cos as cos
from sympy.functions.elementary.hyperbolic import cosh as cosh
from sympy.functions.special.elliptic_integrals import elliptic_e as elliptic_e
from sympy.functions.special.elliptic_integrals import elliptic_k as elliptic_k
from sympy.functions.special.error_functions import erf as erf
from sympy.functions.elementary.exponential import exp as exp
from sympy.functions.elementary.exponential import exp_polar as exp_polar
from sympy.core.function import expand as expand
from sympy.functions.special.error_functions import expint as expint
from sympy.functions.special.error_functions import fresnelc as fresnelc
from sympy.functions.special.error_functions import fresnels as fresnels
from sympy.functions.special.gamma_functions import gamma as gamma
from sympy.functions.elementary.exponential import log as log
from sympy.functions.special.gamma_functions import lowergamma as lowergamma
from sympy.simplify.hyperexpand import pi
from sympy.functions.elementary.complexes import polar_lift as polar_lift
from sympy.polys.polytools import poly as poly
from sympy.simplify.hyperexpand import reduce
from sympy.functions.elementary.miscellaneous import root as root
from sympy.functions.elementary.trigonometric import sin as sin
from sympy.functions.elementary.hyperbolic import sinh as sinh
from sympy.functions.elementary.miscellaneous import sqrt as sqrt
from sympy.core.symbol import symbols as symbols
from sympy.functions.special.gamma_functions import uppergamma as uppergamma
def add_formulae(formulae):
    a, b, c, z = symbols('a b c, z', cls=Dummy)

    def add(ap, bq, res):
        func = Hyper_Function(ap, bq)
        formulae.append(Formula(func, z, res, (a, b, c)))

    def addb(ap, bq, B, C, M):
        func = Hyper_Function(ap, bq)
        formulae.append(Formula(func, z, None, (a, b, c), B, C, M))
    add((), (), exp(z))
    add((a,), (), HyperRep_power1(-a, z))
    addb((a, a - S.Half), (2 * a,), Matrix([HyperRep_power2(a, z), HyperRep_power2(a + S.Half, z) / 2]), Matrix([[1, 0]]), Matrix([[(a - S.Half) * z / (1 - z), (S.Half - a) * z / (1 - z)], [a / (1 - z), a * (z - 2) / (1 - z)]]))
    addb((1, 1), (2,), Matrix([HyperRep_log1(z), 1]), Matrix([[-1 / z, 0]]), Matrix([[0, z / (z - 1)], [0, 0]]))
    addb((S.Half, 1), (S('3/2'),), Matrix([HyperRep_atanh(z), 1]), Matrix([[1, 0]]), Matrix([[Rational(-1, 2), 1 / (1 - z) / 2], [0, 0]]))
    addb((S.Half, S.Half), (S('3/2'),), Matrix([HyperRep_asin1(z), HyperRep_power1(Rational(-1, 2), z)]), Matrix([[1, 0]]), Matrix([[Rational(-1, 2), S.Half], [0, z / (1 - z) / 2]]))
    addb((a, S.Half + a), (S.Half,), Matrix([HyperRep_sqrts1(-a, z), -HyperRep_sqrts2(-a - S.Half, z)]), Matrix([[1, 0]]), Matrix([[0, -a], [z * (-2 * a - 1) / 2 / (1 - z), S.Half - z * (-2 * a - 1) / (1 - z)]]))
    addb([a, -a], [S.Half], Matrix([HyperRep_cosasin(a, z), HyperRep_sinasin(a, z)]), Matrix([[1, 0]]), Matrix([[0, -a], [a * z / (1 - z), 1 / (1 - z) / 2]]))
    addb([1, 1], [3 * S.Half], Matrix([HyperRep_asin2(z), 1]), Matrix([[1, 0]]), Matrix([[(z - S.Half) / (1 - z), 1 / (1 - z) / 2], [0, 0]]))
    addb([S.Half, S.Half], [S.One], Matrix([elliptic_k(z), elliptic_e(z)]), Matrix([[2 / pi, 0]]), Matrix([[Rational(-1, 2), -1 / (2 * z - 2)], [Rational(-1, 2), S.Half]]))
    addb([Rational(-1, 2), S.Half], [S.One], Matrix([elliptic_k(z), elliptic_e(z)]), Matrix([[0, 2 / pi]]), Matrix([[Rational(-1, 2), -1 / (2 * z - 2)], [Rational(-1, 2), S.Half]]))
    addb([Rational(-1, 2), 1, 1], [S.Half, 2], Matrix([z * HyperRep_atanh(z), HyperRep_log1(z), 1]), Matrix([[Rational(-2, 3), -S.One / (3 * z), Rational(2, 3)]]), Matrix([[S.Half, 0, z / (1 - z) / 2], [0, 0, z / (z - 1)], [0, 0, 0]]))
    addb([Rational(-1, 2), 1, 1], [2, 2], Matrix([HyperRep_power1(S.Half, z), HyperRep_log2(z), 1]), Matrix([[Rational(4, 9) - 16 / (9 * z), 4 / (3 * z), 16 / (9 * z)]]), Matrix([[z / 2 / (z - 1), 0, 0], [1 / (2 * (z - 1)), 0, S.Half], [0, 0, 0]]))
    addb([1], [b], Matrix([z ** (1 - b) * exp(z) * lowergamma(b - 1, z), 1]), Matrix([[b - 1, 0]]), Matrix([[1 - b + z, 1], [0, 0]]))
    addb([a], [2 * a], Matrix([z ** (S.Half - a) * exp(z / 2) * besseli(a - S.Half, z / 2) * gamma(a + S.Half) / 4 ** (S.Half - a), z ** (S.Half - a) * exp(z / 2) * besseli(a + S.Half, z / 2) * gamma(a + S.Half) / 4 ** (S.Half - a)]), Matrix([[1, 0]]), Matrix([[z / 2, z / 2], [z / 2, z / 2 - 2 * a]]))
    mz = polar_lift(-1) * z
    addb([a], [a + 1], Matrix([mz ** (-a) * a * lowergamma(a, mz), a * exp(z)]), Matrix([[1, 0]]), Matrix([[-a, 1], [0, z]]))
    add([Rational(-1, 2)], [S.Half], exp(z) - sqrt(pi * z) * -I * erf(I * sqrt(z)))
    addb([1], [Rational(3, 4), Rational(5, 4)], Matrix([sqrt(pi) * (I * sinh(2 * sqrt(z)) * fresnels(2 * root(z, 4) * exp(I * pi / 4) / sqrt(pi)) + cosh(2 * sqrt(z)) * fresnelc(2 * root(z, 4) * exp(I * pi / 4) / sqrt(pi))) * exp(-I * pi / 4) / (2 * root(z, 4)), sqrt(pi) * root(z, 4) * (sinh(2 * sqrt(z)) * fresnelc(2 * root(z, 4) * exp(I * pi / 4) / sqrt(pi)) + I * cosh(2 * sqrt(z)) * fresnels(2 * root(z, 4) * exp(I * pi / 4) / sqrt(pi))) * exp(-I * pi / 4) / 2, 1]), Matrix([[1, 0, 0]]), Matrix([[Rational(-1, 4), 1, Rational(1, 4)], [z, Rational(1, 4), 0], [0, 0, 0]]))
    addb([S.Half, a], [Rational(3, 2), a + 1], Matrix([a / (2 * a - 1) * -I * sqrt(pi / z) * erf(I * sqrt(z)), a / (2 * a - 1) * (polar_lift(-1) * z) ** (-a) * lowergamma(a, polar_lift(-1) * z), a / (2 * a - 1) * exp(z)]), Matrix([[1, -1, 0]]), Matrix([[Rational(-1, 2), 0, 1], [0, -a, 1], [0, 0, z]]))
    addb([1, 1], [2, 2], Matrix([Ei(z) - log(z), exp(z), 1, EulerGamma]), Matrix([[1 / z, 0, 0, -1 / z]]), Matrix([[0, 1, -1, 0], [0, z, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]))
    add((), (S.Half,), cosh(2 * sqrt(z)))
    addb([], [b], Matrix([gamma(b) * z ** ((1 - b) / 2) * besseli(b - 1, 2 * sqrt(z)), gamma(b) * z ** (1 - b / 2) * besseli(b, 2 * sqrt(z))]), Matrix([[1, 0]]), Matrix([[0, 1], [z, 1 - b]]))
    x = 4 * z ** Rational(1, 4)

    def fp(a, z):
        return besseli(a, x) + besselj(a, x)

    def fm(a, z):
        return besseli(a, x) - besselj(a, x)
    addb([], [S.Half, a, a + S.Half], Matrix([fp(2 * a - 1, z), fm(2 * a, z) * z ** Rational(1, 4), fm(2 * a - 1, z) * sqrt(z), fp(2 * a, z) * z ** Rational(3, 4)]) * 2 ** (-2 * a) * gamma(2 * a) * z ** ((1 - 2 * a) / 4), Matrix([[1, 0, 0, 0]]), Matrix([[0, 1, 0, 0], [0, S.Half - a, 1, 0], [0, 0, S.Half, 1], [z, 0, 0, 1 - a]]))
    x = 2 * (4 * z) ** Rational(1, 4) * exp_polar(I * pi / 4)
    addb([], [a, a + S.Half, 2 * a], (2 * sqrt(polar_lift(-1) * z)) ** (1 - 2 * a) * gamma(2 * a) ** 2 * Matrix([besselj(2 * a - 1, x) * besseli(2 * a - 1, x), x * (besseli(2 * a, x) * besselj(2 * a - 1, x) - besseli(2 * a - 1, x) * besselj(2 * a, x)), x ** 2 * besseli(2 * a, x) * besselj(2 * a, x), x ** 3 * (besseli(2 * a, x) * besselj(2 * a - 1, x) + besseli(2 * a - 1, x) * besselj(2 * a, x))]), Matrix([[1, 0, 0, 0]]), Matrix([[0, Rational(1, 4), 0, 0], [0, (1 - 2 * a) / 2, Rational(-1, 2), 0], [0, 0, 1 - 2 * a, Rational(1, 4)], [-32 * z, 0, 0, 1 - a]]))
    addb([a], [a - S.Half, 2 * a], Matrix([z ** (S.Half - a) * besseli(a - S.Half, sqrt(z)) ** 2, z ** (1 - a) * besseli(a - S.Half, sqrt(z)) * besseli(a - Rational(3, 2), sqrt(z)), z ** (Rational(3, 2) - a) * besseli(a - Rational(3, 2), sqrt(z)) ** 2]), Matrix([[-gamma(a + S.Half) ** 2 / 4 ** (S.Half - a), 2 * gamma(a - S.Half) * gamma(a + S.Half) / 4 ** (1 - a), 0]]), Matrix([[1 - 2 * a, 1, 0], [z / 2, S.Half - a, S.Half], [0, z, 0]]))
    addb([S.Half], [b, 2 - b], pi * (1 - b) / sin(pi * b) * Matrix([besseli(1 - b, sqrt(z)) * besseli(b - 1, sqrt(z)), sqrt(z) * (besseli(-b, sqrt(z)) * besseli(b - 1, sqrt(z)) + besseli(1 - b, sqrt(z)) * besseli(b, sqrt(z))), besseli(-b, sqrt(z)) * besseli(b, sqrt(z))]), Matrix([[1, 0, 0]]), Matrix([[b - 1, S.Half, 0], [z, 0, z], [0, S.Half, -b]]))
    addb([S.Half], [Rational(3, 2), Rational(3, 2)], Matrix([Shi(2 * sqrt(z)) / 2 / sqrt(z), sinh(2 * sqrt(z)) / 2 / sqrt(z), cosh(2 * sqrt(z))]), Matrix([[1, 0, 0]]), Matrix([[Rational(-1, 2), S.Half, 0], [0, Rational(-1, 2), S.Half], [0, 2 * z, 0]]))
    addb([Rational(3, 4)], [Rational(3, 2), Rational(7, 4)], Matrix([fresnels(exp(pi * I / 4) * root(z, 4) * 2 / sqrt(pi)) / (pi * (exp(pi * I / 4) * root(z, 4) * 2 / sqrt(pi)) ** 3), sinh(2 * sqrt(z)) / sqrt(z), cosh(2 * sqrt(z))]), Matrix([[6, 0, 0]]), Matrix([[Rational(-3, 4), Rational(1, 16), 0], [0, Rational(-1, 2), 1], [0, z, 0]]))
    addb([Rational(1, 4)], [S.Half, Rational(5, 4)], Matrix([sqrt(pi) * exp(-I * pi / 4) * fresnelc(2 * root(z, 4) * exp(I * pi / 4) / sqrt(pi)) / (2 * root(z, 4)), cosh(2 * sqrt(z)), sinh(2 * sqrt(z)) * sqrt(z)]), Matrix([[1, 0, 0]]), Matrix([[Rational(-1, 4), Rational(1, 4), 0], [0, 0, 1], [0, z, S.Half]]))
    addb([a, a + S.Half], [2 * a, b, 2 * a - b + 1], gamma(b) * gamma(2 * a - b + 1) * (sqrt(z) / 2) ** (1 - 2 * a) * Matrix([besseli(b - 1, sqrt(z)) * besseli(2 * a - b, sqrt(z)), sqrt(z) * besseli(b, sqrt(z)) * besseli(2 * a - b, sqrt(z)), sqrt(z) * besseli(b - 1, sqrt(z)) * besseli(2 * a - b + 1, sqrt(z)), besseli(b, sqrt(z)) * besseli(2 * a - b + 1, sqrt(z))]), Matrix([[1, 0, 0, 0]]), Matrix([[0, S.Half, S.Half, 0], [z / 2, 1 - b, 0, z / 2], [z / 2, 0, b - 2 * a, z / 2], [0, S.Half, S.Half, -2 * a]]))
    addb([1, 1], [2, 2, Rational(3, 2)], Matrix([Chi(2 * sqrt(z)) - log(2 * sqrt(z)), cosh(2 * sqrt(z)), sqrt(z) * sinh(2 * sqrt(z)), 1, EulerGamma]), Matrix([[1 / z, 0, 0, 0, -1 / z]]), Matrix([[0, S.Half, 0, Rational(-1, 2), 0], [0, 0, 1, 0, 0], [0, z, S.Half, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]))
    addb([1, 1, a], [2, 2, a + 1], Matrix([a * (log(-z) + expint(1, -z) + EulerGamma) / (z * (a ** 2 - 2 * a + 1)), a * (-z) ** (-a) * (gamma(a) - uppergamma(a, -z)) / (a - 1) ** 2, a * exp(z) / (a ** 2 - 2 * a + 1), a / (z * (a ** 2 - 2 * a + 1))]), Matrix([[1 - a, 1, -1 / z, 1]]), Matrix([[-1, 0, -1 / z, 1], [0, -a, 1, 0], [0, 0, z, 0], [0, 0, 0, -1]]))
def add_meijerg_formulae(formulae):
    a, b, c, z = list(map(Dummy, 'abcz'))
    rho = Dummy('rho')

    def add(an, ap, bm, bq, B, C, M, matcher):
        formulae.append(MeijerFormula(an, ap, bm, bq, z, [a, b, c, rho], B, C, M, matcher))

    def detect_uppergamma(func):
        x = func.an[0]
        y, z = func.bm
        swapped = False
        if not _mod1((x - y).simplify()):
            swapped = True
            y, z = (z, y)
        if _mod1((x - z).simplify()) or x - z > 0:
            return None
        l = [y, x]
        if swapped:
            l = [x, y]
        return ({rho: y, a: x - y}, G_Function([x], [], l, []))
    add([a + rho], [], [rho, a + rho], [], Matrix([gamma(1 - a) * z ** rho * exp(z) * uppergamma(a, z), gamma(1 - a) * z ** (a + rho)]), Matrix([[1, 0]]), Matrix([[rho + z, -1], [0, a + rho]]), detect_uppergamma)

    def detect_3113(func):
        x = func.an[0]
        u, v, w = func.bm
        if _mod1((u - v).simplify()) == 0:
            if _mod1((v - w).simplify()) == 0:
                return
            sig = (S.Half, S.Half, S.Zero)
            x1, x2, y = (u, v, w)
        elif _mod1((x - u).simplify()) == 0:
            sig = (S.Half, S.Zero, S.Half)
            x1, y, x2 = (u, v, w)
        else:
            sig = (S.Zero, S.Half, S.Half)
            y, x1, x2 = (u, v, w)
        if _mod1((x - x1).simplify()) != 0 or _mod1((x - x2).simplify()) != 0 or _mod1((x - y).simplify()) != S.Half or (x - x1 > 0) or (x - x2 > 0):
            return
        return ({a: x}, G_Function([x], [], [x - S.Half + t for t in sig], []))
    s = sin(2 * sqrt(z))
    c_ = cos(2 * sqrt(z))
    S_ = Si(2 * sqrt(z)) - pi / 2
    C = Ci(2 * sqrt(z))
    add([a], [], [a, a, a - S.Half], [], Matrix([sqrt(pi) * z ** (a - S.Half) * (c_ * S_ - s * C), sqrt(pi) * z ** a * (s * S_ + c_ * C), sqrt(pi) * z ** a]), Matrix([[-2, 0, 0]]), Matrix([[a - S.Half, -1, 0], [z, a, S.Half], [0, 0, a]]), detect_3113)
def make_simp(z):

    def simp(expr):
        numer, denom = expr.as_numer_denom()
        numer = numer.expand()
        c, numer, denom = poly(numer, z).cancel(poly(denom, z))
        return c * numer.as_expr() / denom.as_expr()
    return simp
def debug(*args):
    if SYMPY_DEBUG:
        for a in args:
            print(a, end='')
        print()
class MeijerFormula:

    def __init__(self, an, ap, bm, bq, z, symbols, B, C, M, matcher):
        an, ap, bm, bq = [Tuple(*list(map(expand, w))) for w in [an, ap, bm, bq]]
        self.func = G_Function(an, ap, bm, bq)
        self.z = z
        self.symbols = symbols
        self._matcher = matcher
        self.B = B
        self.C = C
        self.M = M

    @property
    def closed_form(self):
        return reduce(lambda s, m: s + m[0] * m[1], zip(self.C, self.B), S.Zero)

    def try_instantiate(self, func):
        if func.signature != self.func.signature:
            return None
        res = self._matcher(func)
        if res is not None:
            subs, newfunc = res
            return MeijerFormula(newfunc.an, newfunc.ap, newfunc.bm, newfunc.bq, self.z, [], self.B.subs(subs), self.C.subs(subs), self.M.subs(subs), None)
def MeijerFormulaCollection__lookup_origin(self, func):
    if func.signature not in self.formulae:
        return None
    for formula in self.formulae[func.signature]:
        res = formula.try_instantiate(func)
        if res is not None:
            return res
#: sympy.solvers.ode.ode
from sympy.core.add import Add as Add
from sympy.core.function import Derivative as Derivative
from sympy.core.symbol import Dummy as Dummy
from sympy.core.relational import Equality as Eq
from sympy.core.relational import Equality as Equality
from sympy.core.function import Function as Function
from sympy.integrals.integrals import Integral as Integral
from sympy.core.mul import Mul as Mul
from sympy.solvers.ode.ode import S
from sympy.core.symbol import Symbol as Symbol
from sympy.core.symbol import Wild as Wild
from sympy.solvers.ode.ode import _linear_2eq_order1_type6
from sympy.solvers.ode.ode import _linear_2eq_order1_type7
from sympy.polys.polytools import cancel as cancel
from sympy.simplify.radsimp import collect_const as collect_const
from sympy.core.function import diff as diff
from sympy.solvers.ode.ode import dsolve
from sympy.functions.elementary.exponential import exp as exp
from sympy.solvers.ode.ode import get_numbered_constants
from sympy.polys.polytools import lcm as lcm
from sympy.functions.elementary.exponential import log as log
from sympy.solvers.solvers import solve as solve
from sympy.functions.elementary.miscellaneous import sqrt as sqrt
from sympy.core.symbol import symbols as symbols
def check_linear_2eq_order1(eq, func, func_coef):
    x = func[0].func
    y = func[1].func
    fc = func_coef
    t = list(list(eq[0].atoms(Derivative))[0].atoms(Symbol))[0]
    r = {}
    r['a1'] = fc[0, x(t), 1]
    r['a2'] = fc[1, y(t), 1]
    r['b1'] = -fc[0, x(t), 0] / fc[0, x(t), 1]
    r['b2'] = -fc[1, x(t), 0] / fc[1, y(t), 1]
    r['c1'] = -fc[0, y(t), 0] / fc[0, x(t), 1]
    r['c2'] = -fc[1, y(t), 0] / fc[1, y(t), 1]
    forcing = [S.Zero, S.Zero]
    for i in range(2):
        for j in Add.make_args(eq[i]):
            if not j.has(x(t), y(t)):
                forcing[i] += j
    if not (forcing[0].has(t) or forcing[1].has(t)):
        r['d1'] = forcing[0]
        r['d2'] = forcing[1]
    else:
        return None
    p = 0
    q = 0
    p1 = cancel(r['b2'] / cancel(r['b2'] / r['c2']).as_numer_denom()[0])
    p2 = cancel(r['b1'] / cancel(r['b1'] / r['c1']).as_numer_denom()[0])
    for n, i in enumerate([p1, p2]):
        for j in Mul.make_args(collect_const(i)):
            if not j.has(t):
                q = j
            if q and n == 0:
                if (r['b2'] / j - r['b1']) / (r['c1'] - r['c2'] / j) == j:
                    p = 1
            elif q and n == 1:
                if (r['b1'] / j - r['b2']) / (r['c2'] - r['c1'] / j) == j:
                    p = 2
    if r['d1'] != 0 or r['d2'] != 0:
        return None
    elif not any((r[k].has(t) for k in 'a1 a2 b1 b2 c1 c2'.split())):
        return None
    else:
        r['b1'] = r['b1'] / r['a1']
        r['b2'] = r['b2'] / r['a2']
        r['c1'] = r['c1'] / r['a1']
        r['c2'] = r['c2'] / r['a2']
        if p:
            return 'type6'
        else:
            return 'type7'
def check_nonlinear_2eq_order1(eq, func, func_coef):
    t = list(list(eq[0].atoms(Derivative))[0].atoms(Symbol))[0]
    f = Wild('f')
    g = Wild('g')
    u, v = symbols('u, v', cls=Dummy)

    def check_type(x, y):
        r1 = eq[0].match(t * diff(x(t), t) - x(t) + f)
        r2 = eq[1].match(t * diff(y(t), t) - y(t) + g)
        if not (r1 and r2):
            r1 = eq[0].match(diff(x(t), t) - x(t) / t + f / t)
            r2 = eq[1].match(diff(y(t), t) - y(t) / t + g / t)
        if not (r1 and r2):
            r1 = (-eq[0]).match(t * diff(x(t), t) - x(t) + f)
            r2 = (-eq[1]).match(t * diff(y(t), t) - y(t) + g)
        if not (r1 and r2):
            r1 = (-eq[0]).match(diff(x(t), t) - x(t) / t + f / t)
            r2 = (-eq[1]).match(diff(y(t), t) - y(t) / t + g / t)
        if r1 and r2 and (not (r1[f].subs(diff(x(t), t), u).subs(diff(y(t), t), v).has(t) or r2[g].subs(diff(x(t), t), u).subs(diff(y(t), t), v).has(t))):
            return 'type5'
        else:
            return None
    for func_ in func:
        if isinstance(func_, list):
            x = func[0][0].func
            y = func[0][1].func
            eq_type = check_type(x, y)
            if not eq_type:
                eq_type = check_type(y, x)
            return eq_type
    x = func[0].func
    y = func[1].func
    fc = func_coef
    n = Wild('n', exclude=[x(t), y(t)])
    f1 = Wild('f1', exclude=[v, t])
    f2 = Wild('f2', exclude=[v, t])
    g1 = Wild('g1', exclude=[u, t])
    g2 = Wild('g2', exclude=[u, t])
    for i in range(2):
        eqs = 0
        for terms in Add.make_args(eq[i]):
            eqs += terms / fc[i, func[i], 1]
        eq[i] = eqs
    r = eq[0].match(diff(x(t), t) - x(t) ** n * f)
    if r:
        g = (diff(y(t), t) - eq[1]) / r[f]
    if r and (not (g.has(x(t)) or g.subs(y(t), v).has(t) or r[f].subs(x(t), u).subs(y(t), v).has(t))):
        return 'type1'
    r = eq[0].match(diff(x(t), t) - exp(n * x(t)) * f)
    if r:
        g = (diff(y(t), t) - eq[1]) / r[f]
    if r and (not (g.has(x(t)) or g.subs(y(t), v).has(t) or r[f].subs(x(t), u).subs(y(t), v).has(t))):
        return 'type2'
    g = Wild('g')
    r1 = eq[0].match(diff(x(t), t) - f)
    r2 = eq[1].match(diff(y(t), t) - g)
    if r1 and r2 and (not (r1[f].subs(x(t), u).subs(y(t), v).has(t) or r2[g].subs(x(t), u).subs(y(t), v).has(t))):
        return 'type3'
    r1 = eq[0].match(diff(x(t), t) - f)
    r2 = eq[1].match(diff(y(t), t) - g)
    num, den = (r1[f].subs(x(t), u).subs(y(t), v) / r2[g].subs(x(t), u).subs(y(t), v)).as_numer_denom()
    R1 = num.match(f1 * g1)
    R2 = den.match(f2 * g2)
    if R1 and R2:
        return 'type4'
    return None
def check_nonlinear_3eq_order1(eq, func, func_coef):
    x = func[0].func
    y = func[1].func
    z = func[2].func
    fc = func_coef
    t = list(list(eq[0].atoms(Derivative))[0].atoms(Symbol))[0]
    u, v, w = symbols('u, v, w', cls=Dummy)
    a = Wild('a', exclude=[x(t), y(t), z(t), t])
    b = Wild('b', exclude=[x(t), y(t), z(t), t])
    c = Wild('c', exclude=[x(t), y(t), z(t), t])
    f = Wild('f')
    F1 = Wild('F1')
    F2 = Wild('F2')
    F3 = Wild('F3')
    for i in range(3):
        eqs = 0
        for terms in Add.make_args(eq[i]):
            eqs += terms / fc[i, func[i], 1]
        eq[i] = eqs
    r1 = eq[0].match(diff(x(t), t) - a * y(t) * z(t))
    r2 = eq[1].match(diff(y(t), t) - b * z(t) * x(t))
    r3 = eq[2].match(diff(z(t), t) - c * x(t) * y(t))
    if r1 and r2 and r3:
        num1, den1 = r1[a].as_numer_denom()
        num2, den2 = r2[b].as_numer_denom()
        num3, den3 = r3[c].as_numer_denom()
        if solve([num1 * u - den1 * (v - w), num2 * v - den2 * (w - u), num3 * w - den3 * (u - v)], [u, v]):
            return 'type1'
    r = eq[0].match(diff(x(t), t) - y(t) * z(t) * f)
    if r:
        r1 = collect_const(r[f]).match(a * f)
        r2 = ((diff(y(t), t) - eq[1]) / r1[f]).match(b * z(t) * x(t))
        r3 = ((diff(z(t), t) - eq[2]) / r1[f]).match(c * x(t) * y(t))
    if r1 and r2 and r3:
        num1, den1 = r1[a].as_numer_denom()
        num2, den2 = r2[b].as_numer_denom()
        num3, den3 = r3[c].as_numer_denom()
        if solve([num1 * u - den1 * (v - w), num2 * v - den2 * (w - u), num3 * w - den3 * (u - v)], [u, v]):
            return 'type2'
    r = eq[0].match(diff(x(t), t) - (F2 - F3))
    if r:
        r1 = collect_const(r[F2]).match(c * F2)
        r1.update(collect_const(r[F3]).match(b * F3))
        if r1:
            if eq[1].has(r1[F2]) and (not eq[1].has(r1[F3])):
                r1[F2], r1[F3] = (r1[F3], r1[F2])
                r1[c], r1[b] = (-r1[b], -r1[c])
            r2 = eq[1].match(diff(y(t), t) - a * r1[F3] + r1[c] * F1)
        if r2:
            r3 = eq[2] == diff(z(t), t) - r1[b] * r2[F1] + r2[a] * r1[F2]
        if r1 and r2 and r3:
            return 'type3'
    r = eq[0].match(diff(x(t), t) - z(t) * F2 + y(t) * F3)
    if r:
        r1 = collect_const(r[F2]).match(c * F2)
        r1.update(collect_const(r[F3]).match(b * F3))
        if r1:
            if eq[1].has(r1[F2]) and (not eq[1].has(r1[F3])):
                r1[F2], r1[F3] = (r1[F3], r1[F2])
                r1[c], r1[b] = (-r1[b], -r1[c])
            r2 = (diff(y(t), t) - eq[1]).match(a * x(t) * r1[F3] - r1[c] * z(t) * F1)
        if r2:
            r3 = diff(z(t), t) - eq[2] == r1[b] * y(t) * r2[F1] - r2[a] * x(t) * r1[F2]
        if r1 and r2 and r3:
            return 'type4'
    r = (diff(x(t), t) - eq[0]).match(x(t) * (F2 - F3))
    if r:
        r1 = collect_const(r[F2]).match(c * F2)
        r1.update(collect_const(r[F3]).match(b * F3))
        if r1:
            if eq[1].has(r1[F2]) and (not eq[1].has(r1[F3])):
                r1[F2], r1[F3] = (r1[F3], r1[F2])
                r1[c], r1[b] = (-r1[b], -r1[c])
            r2 = (diff(y(t), t) - eq[1]).match(y(t) * (a * r1[F3] - r1[c] * F1))
        if r2:
            r3 = diff(z(t), t) - eq[2] == z(t) * (r1[b] * r2[F1] - r2[a] * r1[F2])
        if r1 and r2 and r3:
            return 'type5'
    return None
def sysode_linear_2eq_order1(match_):
    x = match_['func'][0].func
    y = match_['func'][1].func
    func = match_['func']
    fc = match_['func_coeff']
    eq = match_['eq']
    r = {}
    t = list(list(eq[0].atoms(Derivative))[0].atoms(Symbol))[0]
    for i in range(2):
        eq[i] = Add(*[terms / fc[i, func[i], 1] for terms in Add.make_args(eq[i])])
    r['a'] = -fc[0, x(t), 0] / fc[0, x(t), 1]
    r['c'] = -fc[1, x(t), 0] / fc[1, y(t), 1]
    r['b'] = -fc[0, y(t), 0] / fc[0, x(t), 1]
    r['d'] = -fc[1, y(t), 0] / fc[1, y(t), 1]
    forcing = [S.Zero, S.Zero]
    for i in range(2):
        for j in Add.make_args(eq[i]):
            if not j.has(x(t), y(t)):
                forcing[i] += j
    if not (forcing[0].has(t) or forcing[1].has(t)):
        r['k1'] = forcing[0]
        r['k2'] = forcing[1]
    else:
        raise NotImplementedError('Only homogeneous problems are supported' + ' (and constant inhomogeneity)')
    if match_['type_of_equation'] == 'type6':
        sol = _linear_2eq_order1_type6(x, y, t, r, eq)
    if match_['type_of_equation'] == 'type7':
        sol = _linear_2eq_order1_type7(x, y, t, r, eq)
    return sol
def sysode_nonlinear_2eq_order1(match_):
    func = match_['func']
    eq = match_['eq']
    fc = match_['func_coeff']
    t = list(list(eq[0].atoms(Derivative))[0].atoms(Symbol))[0]
    if match_['type_of_equation'] == 'type5':
        sol = _nonlinear_2eq_order1_type5(func, t, eq)
        return sol
    x = func[0].func
    y = func[1].func
    for i in range(2):
        eqs = 0
        for terms in Add.make_args(eq[i]):
            eqs += terms / fc[i, func[i], 1]
        eq[i] = eqs
    if match_['type_of_equation'] == 'type1':
        sol = _nonlinear_2eq_order1_type1(x, y, t, eq)
    elif match_['type_of_equation'] == 'type2':
        sol = _nonlinear_2eq_order1_type2(x, y, t, eq)
    elif match_['type_of_equation'] == 'type3':
        sol = _nonlinear_2eq_order1_type3(x, y, t, eq)
    elif match_['type_of_equation'] == 'type4':
        sol = _nonlinear_2eq_order1_type4(x, y, t, eq)
    return sol
def _nonlinear_2eq_order1_type1(x, y, t, eq):
    C1, C2 = get_numbered_constants(eq, num=2)
    n = Wild('n', exclude=[x(t), y(t)])
    f = Wild('f')
    u, v = symbols('u, v')
    r = eq[0].match(diff(x(t), t) - x(t) ** n * f)
    g = ((diff(y(t), t) - eq[1]) / r[f]).subs(y(t), v)
    F = r[f].subs(x(t), u).subs(y(t), v)
    n = r[n]
    if n != 1:
        phi = (C1 + (1 - n) * Integral(1 / g, v)) ** (1 / (1 - n))
    else:
        phi = C1 * exp(Integral(1 / g, v))
    phi = phi.doit()
    sol2 = solve(Integral(1 / (g * F.subs(u, phi)), v).doit() - t - C2, v)
    sol = []
    for sols in sol2:
        sol.append(Eq(x(t), phi.subs(v, sols)))
        sol.append(Eq(y(t), sols))
    return sol
def _nonlinear_2eq_order1_type2(x, y, t, eq):
    C1, C2 = get_numbered_constants(eq, num=2)
    n = Wild('n', exclude=[x(t), y(t)])
    f = Wild('f')
    u, v = symbols('u, v')
    r = eq[0].match(diff(x(t), t) - exp(n * x(t)) * f)
    g = ((diff(y(t), t) - eq[1]) / r[f]).subs(y(t), v)
    F = r[f].subs(x(t), u).subs(y(t), v)
    n = r[n]
    if n:
        phi = -1 / n * log(C1 - n * Integral(1 / g, v))
    else:
        phi = C1 + Integral(1 / g, v)
    phi = phi.doit()
    sol2 = solve(Integral(1 / (g * F.subs(u, phi)), v).doit() - t - C2, v)
    sol = []
    for sols in sol2:
        sol.append(Eq(x(t), phi.subs(v, sols)))
        sol.append(Eq(y(t), sols))
    return sol
def _nonlinear_2eq_order1_type3(x, y, t, eq):
    C1, C2, C3, C4 = get_numbered_constants(eq, num=4)
    v = Function('v')
    u = Symbol('u')
    f = Wild('f')
    g = Wild('g')
    r1 = eq[0].match(diff(x(t), t) - f)
    r2 = eq[1].match(diff(y(t), t) - g)
    F = r1[f].subs(x(t), u).subs(y(t), v(u))
    G = r2[g].subs(x(t), u).subs(y(t), v(u))
    sol2r = dsolve(Eq(diff(v(u), u), G / F))
    if isinstance(sol2r, Equality):
        sol2r = [sol2r]
    for sol2s in sol2r:
        sol1 = solve(Integral(1 / F.subs(v(u), sol2s.rhs), u).doit() - t - C2, u)
    sol = []
    for sols in sol1:
        sol.append(Eq(x(t), sols))
        sol.append(Eq(y(t), sol2s.rhs.subs(u, sols)))
    return sol
def _nonlinear_2eq_order1_type4(x, y, t, eq):
    C1, C2 = get_numbered_constants(eq, num=2)
    u, v = symbols('u, v')
    U, V = symbols('U, V', cls=Function)
    f = Wild('f')
    g = Wild('g')
    f1 = Wild('f1', exclude=[v, t])
    f2 = Wild('f2', exclude=[v, t])
    g1 = Wild('g1', exclude=[u, t])
    g2 = Wild('g2', exclude=[u, t])
    r1 = eq[0].match(diff(x(t), t) - f)
    r2 = eq[1].match(diff(y(t), t) - g)
    num, den = (r1[f].subs(x(t), u).subs(y(t), v) / r2[g].subs(x(t), u).subs(y(t), v)).as_numer_denom()
    R1 = num.match(f1 * g1)
    R2 = den.match(f2 * g2)
    phi = r1[f].subs(x(t), u).subs(y(t), v) / num
    F1 = R1[f1]
    F2 = R2[f2]
    G1 = R1[g1]
    G2 = R2[g2]
    sol1r = solve(Integral(F2 / F1, u).doit() - Integral(G1 / G2, v).doit() - C1, u)
    sol2r = solve(Integral(F2 / F1, u).doit() - Integral(G1 / G2, v).doit() - C1, v)
    sol = []
    for sols in sol1r:
        sol.append(Eq(y(t), dsolve(diff(V(t), t) - F2.subs(u, sols).subs(v, V(t)) * G2.subs(v, V(t)) * phi.subs(u, sols).subs(v, V(t))).rhs))
    for sols in sol2r:
        sol.append(Eq(x(t), dsolve(diff(U(t), t) - F1.subs(u, U(t)) * G1.subs(v, sols).subs(u, U(t)) * phi.subs(v, sols).subs(u, U(t))).rhs))
    return set(sol)
def _nonlinear_2eq_order1_type5(func, t, eq):
    C1, C2 = get_numbered_constants(eq, num=2)
    f = Wild('f')
    g = Wild('g')

    def check_type(x, y):
        r1 = eq[0].match(t * diff(x(t), t) - x(t) + f)
        r2 = eq[1].match(t * diff(y(t), t) - y(t) + g)
        if not (r1 and r2):
            r1 = eq[0].match(diff(x(t), t) - x(t) / t + f / t)
            r2 = eq[1].match(diff(y(t), t) - y(t) / t + g / t)
        if not (r1 and r2):
            r1 = (-eq[0]).match(t * diff(x(t), t) - x(t) + f)
            r2 = (-eq[1]).match(t * diff(y(t), t) - y(t) + g)
        if not (r1 and r2):
            r1 = (-eq[0]).match(diff(x(t), t) - x(t) / t + f / t)
            r2 = (-eq[1]).match(diff(y(t), t) - y(t) / t + g / t)
        return [r1, r2]
    for func_ in func:
        if isinstance(func_, list):
            x = func[0][0].func
            y = func[0][1].func
            [r1, r2] = check_type(x, y)
            if not (r1 and r2):
                [r1, r2] = check_type(y, x)
                x, y = (y, x)
    x1 = diff(x(t), t)
    y1 = diff(y(t), t)
    return {Eq(x(t), C1 * t + r1[f].subs(x1, C1).subs(y1, C2)), Eq(y(t), C2 * t + r2[g].subs(x1, C1).subs(y1, C2))}
def sysode_nonlinear_3eq_order1(match_):
    x = match_['func'][0].func
    y = match_['func'][1].func
    z = match_['func'][2].func
    eq = match_['eq']
    t = list(list(eq[0].atoms(Derivative))[0].atoms(Symbol))[0]
    if match_['type_of_equation'] == 'type1':
        sol = _nonlinear_3eq_order1_type1(x, y, z, t, eq)
    if match_['type_of_equation'] == 'type2':
        sol = _nonlinear_3eq_order1_type2(x, y, z, t, eq)
    if match_['type_of_equation'] == 'type3':
        sol = _nonlinear_3eq_order1_type3(x, y, z, t, eq)
    if match_['type_of_equation'] == 'type4':
        sol = _nonlinear_3eq_order1_type4(x, y, z, t, eq)
    if match_['type_of_equation'] == 'type5':
        sol = _nonlinear_3eq_order1_type5(x, y, z, t, eq)
    return sol
def _nonlinear_3eq_order1_type1(x, y, z, t, eq):
    C1, C2 = get_numbered_constants(eq, num=2)
    u, v, w = symbols('u, v, w')
    p = Wild('p', exclude=[x(t), y(t), z(t), t])
    q = Wild('q', exclude=[x(t), y(t), z(t), t])
    s = Wild('s', exclude=[x(t), y(t), z(t), t])
    r = (diff(x(t), t) - eq[0]).match(p * y(t) * z(t))
    r.update((diff(y(t), t) - eq[1]).match(q * z(t) * x(t)))
    r.update((diff(z(t), t) - eq[2]).match(s * x(t) * y(t)))
    n1, d1 = r[p].as_numer_denom()
    n2, d2 = r[q].as_numer_denom()
    n3, d3 = r[s].as_numer_denom()
    val = solve([n1 * u - d1 * v + d1 * w, d2 * u + n2 * v - d2 * w, d3 * u - d3 * v - n3 * w], [u, v])
    vals = [val[v], val[u]]
    c = lcm(vals[0].as_numer_denom()[1], vals[1].as_numer_denom()[1])
    b = vals[0].subs(w, c)
    a = vals[1].subs(w, c)
    y_x = sqrt((c * C1 - C2 - a * (c - a) * x(t) ** 2) / (b * (c - b)))
    z_x = sqrt((b * C1 - C2 - a * (b - a) * x(t) ** 2) / (c * (b - c)))
    z_y = sqrt((a * C1 - C2 - b * (a - b) * y(t) ** 2) / (c * (a - c)))
    x_y = sqrt((c * C1 - C2 - b * (c - b) * y(t) ** 2) / (a * (c - a)))
    x_z = sqrt((b * C1 - C2 - c * (b - c) * z(t) ** 2) / (a * (b - a)))
    y_z = sqrt((a * C1 - C2 - c * (a - c) * z(t) ** 2) / (b * (a - b)))
    sol1 = dsolve(a * diff(x(t), t) - (b - c) * y_x * z_x)
    sol2 = dsolve(b * diff(y(t), t) - (c - a) * z_y * x_y)
    sol3 = dsolve(c * diff(z(t), t) - (a - b) * x_z * y_z)
    return [sol1, sol2, sol3]
def _nonlinear_3eq_order1_type2(x, y, z, t, eq):
    C1, C2 = get_numbered_constants(eq, num=2)
    u, v, w = symbols('u, v, w')
    p = Wild('p', exclude=[x(t), y(t), z(t), t])
    q = Wild('q', exclude=[x(t), y(t), z(t), t])
    s = Wild('s', exclude=[x(t), y(t), z(t), t])
    f = Wild('f')
    r1 = (diff(x(t), t) - eq[0]).match(y(t) * z(t) * f)
    r = collect_const(r1[f]).match(p * f)
    r.update(((diff(y(t), t) - eq[1]) / r[f]).match(q * z(t) * x(t)))
    r.update(((diff(z(t), t) - eq[2]) / r[f]).match(s * x(t) * y(t)))
    n1, d1 = r[p].as_numer_denom()
    n2, d2 = r[q].as_numer_denom()
    n3, d3 = r[s].as_numer_denom()
    val = solve([n1 * u - d1 * v + d1 * w, d2 * u + n2 * v - d2 * w, -d3 * u + d3 * v + n3 * w], [u, v])
    vals = [val[v], val[u]]
    c = lcm(vals[0].as_numer_denom()[1], vals[1].as_numer_denom()[1])
    a = vals[0].subs(w, c)
    b = vals[1].subs(w, c)
    y_x = sqrt((c * C1 - C2 - a * (c - a) * x(t) ** 2) / (b * (c - b)))
    z_x = sqrt((b * C1 - C2 - a * (b - a) * x(t) ** 2) / (c * (b - c)))
    z_y = sqrt((a * C1 - C2 - b * (a - b) * y(t) ** 2) / (c * (a - c)))
    x_y = sqrt((c * C1 - C2 - b * (c - b) * y(t) ** 2) / (a * (c - a)))
    x_z = sqrt((b * C1 - C2 - c * (b - c) * z(t) ** 2) / (a * (b - a)))
    y_z = sqrt((a * C1 - C2 - c * (a - c) * z(t) ** 2) / (b * (a - b)))
    sol1 = dsolve(a * diff(x(t), t) - (b - c) * y_x * z_x * r[f])
    sol2 = dsolve(b * diff(y(t), t) - (c - a) * z_y * x_y * r[f])
    sol3 = dsolve(c * diff(z(t), t) - (a - b) * x_z * y_z * r[f])
    return [sol1, sol2, sol3]
def _nonlinear_3eq_order1_type3(x, y, z, t, eq):
    C1 = get_numbered_constants(eq, num=1)
    u, v, w = symbols('u, v, w')
    fu, fv, fw = symbols('u, v, w', cls=Function)
    p = Wild('p', exclude=[x(t), y(t), z(t), t])
    q = Wild('q', exclude=[x(t), y(t), z(t), t])
    s = Wild('s', exclude=[x(t), y(t), z(t), t])
    F1, F2, F3 = symbols('F1, F2, F3', cls=Wild)
    r1 = (diff(x(t), t) - eq[0]).match(F2 - F3)
    r = collect_const(r1[F2]).match(s * F2)
    r.update(collect_const(r1[F3]).match(q * F3))
    if eq[1].has(r[F2]) and (not eq[1].has(r[F3])):
        r[F2], r[F3] = (r[F3], r[F2])
        r[s], r[q] = (-r[q], -r[s])
    r.update((diff(y(t), t) - eq[1]).match(p * r[F3] - r[s] * F1))
    a = r[p]
    b = r[q]
    c = r[s]
    F1 = r[F1].subs(x(t), u).subs(y(t), v).subs(z(t), w)
    F2 = r[F2].subs(x(t), u).subs(y(t), v).subs(z(t), w)
    F3 = r[F3].subs(x(t), u).subs(y(t), v).subs(z(t), w)
    z_xy = (C1 - a * u - b * v) / c
    y_zx = (C1 - a * u - c * w) / b
    x_yz = (C1 - b * v - c * w) / a
    y_x = dsolve(diff(fv(u), u) - ((a * F3 - c * F1) / (c * F2 - b * F3)).subs(w, z_xy).subs(v, fv(u))).rhs
    z_x = dsolve(diff(fw(u), u) - ((b * F1 - a * F2) / (c * F2 - b * F3)).subs(v, y_zx).subs(w, fw(u))).rhs
    z_y = dsolve(diff(fw(v), v) - ((b * F1 - a * F2) / (a * F3 - c * F1)).subs(u, x_yz).subs(w, fw(v))).rhs
    x_y = dsolve(diff(fu(v), v) - ((c * F2 - b * F3) / (a * F3 - c * F1)).subs(w, z_xy).subs(u, fu(v))).rhs
    y_z = dsolve(diff(fv(w), w) - ((a * F3 - c * F1) / (b * F1 - a * F2)).subs(u, x_yz).subs(v, fv(w))).rhs
    x_z = dsolve(diff(fu(w), w) - ((c * F2 - b * F3) / (b * F1 - a * F2)).subs(v, y_zx).subs(u, fu(w))).rhs
    sol1 = dsolve(diff(fu(t), t) - (c * F2 - b * F3).subs(v, y_x).subs(w, z_x).subs(u, fu(t))).rhs
    sol2 = dsolve(diff(fv(t), t) - (a * F3 - c * F1).subs(u, x_y).subs(w, z_y).subs(v, fv(t))).rhs
    sol3 = dsolve(diff(fw(t), t) - (b * F1 - a * F2).subs(u, x_z).subs(v, y_z).subs(w, fw(t))).rhs
    return [sol1, sol2, sol3]
def _nonlinear_3eq_order1_type4(x, y, z, t, eq):
    C1 = get_numbered_constants(eq, num=1)
    u, v, w = symbols('u, v, w')
    p = Wild('p', exclude=[x(t), y(t), z(t), t])
    q = Wild('q', exclude=[x(t), y(t), z(t), t])
    s = Wild('s', exclude=[x(t), y(t), z(t), t])
    F1, F2, F3 = symbols('F1, F2, F3', cls=Wild)
    r1 = eq[0].match(diff(x(t), t) - z(t) * F2 + y(t) * F3)
    r = collect_const(r1[F2]).match(s * F2)
    r.update(collect_const(r1[F3]).match(q * F3))
    if eq[1].has(r[F2]) and (not eq[1].has(r[F3])):
        r[F2], r[F3] = (r[F3], r[F2])
        r[s], r[q] = (-r[q], -r[s])
    r.update((diff(y(t), t) - eq[1]).match(p * x(t) * r[F3] - r[s] * z(t) * F1))
    a = r[p]
    b = r[q]
    c = r[s]
    F1 = r[F1].subs(x(t), u).subs(y(t), v).subs(z(t), w)
    F2 = r[F2].subs(x(t), u).subs(y(t), v).subs(z(t), w)
    F3 = r[F3].subs(x(t), u).subs(y(t), v).subs(z(t), w)
    x_yz = sqrt((C1 - b * v ** 2 - c * w ** 2) / a)
    y_zx = sqrt((C1 - c * w ** 2 - a * u ** 2) / b)
    z_xy = sqrt((C1 - a * u ** 2 - b * v ** 2) / c)
    y_x = dsolve(diff(v(u), u) - ((a * u * F3 - c * w * F1) / (c * w * F2 - b * v * F3)).subs(w, z_xy).subs(v, v(u))).rhs
    z_x = dsolve(diff(w(u), u) - ((b * v * F1 - a * u * F2) / (c * w * F2 - b * v * F3)).subs(v, y_zx).subs(w, w(u))).rhs
    z_y = dsolve(diff(w(v), v) - ((b * v * F1 - a * u * F2) / (a * u * F3 - c * w * F1)).subs(u, x_yz).subs(w, w(v))).rhs
    x_y = dsolve(diff(u(v), v) - ((c * w * F2 - b * v * F3) / (a * u * F3 - c * w * F1)).subs(w, z_xy).subs(u, u(v))).rhs
    y_z = dsolve(diff(v(w), w) - ((a * u * F3 - c * w * F1) / (b * v * F1 - a * u * F2)).subs(u, x_yz).subs(v, v(w))).rhs
    x_z = dsolve(diff(u(w), w) - ((c * w * F2 - b * v * F3) / (b * v * F1 - a * u * F2)).subs(v, y_zx).subs(u, u(w))).rhs
    sol1 = dsolve(diff(u(t), t) - (c * w * F2 - b * v * F3).subs(v, y_x).subs(w, z_x).subs(u, u(t))).rhs
    sol2 = dsolve(diff(v(t), t) - (a * u * F3 - c * w * F1).subs(u, x_y).subs(w, z_y).subs(v, v(t))).rhs
    sol3 = dsolve(diff(w(t), t) - (b * v * F1 - a * u * F2).subs(u, x_z).subs(v, y_z).subs(w, w(t))).rhs
    return [sol1, sol2, sol3]
def _nonlinear_3eq_order1_type5(x, y, z, t, eq):
    C1 = get_numbered_constants(eq, num=1)
    u, v, w = symbols('u, v, w')
    fu, fv, fw = symbols('u, v, w', cls=Function)
    p = Wild('p', exclude=[x(t), y(t), z(t), t])
    q = Wild('q', exclude=[x(t), y(t), z(t), t])
    s = Wild('s', exclude=[x(t), y(t), z(t), t])
    F1, F2, F3 = symbols('F1, F2, F3', cls=Wild)
    r1 = eq[0].match(diff(x(t), t) - x(t) * F2 + x(t) * F3)
    r = collect_const(r1[F2]).match(s * F2)
    r.update(collect_const(r1[F3]).match(q * F3))
    if eq[1].has(r[F2]) and (not eq[1].has(r[F3])):
        r[F2], r[F3] = (r[F3], r[F2])
        r[s], r[q] = (-r[q], -r[s])
    r.update((diff(y(t), t) - eq[1]).match(y(t) * (p * r[F3] - r[s] * F1)))
    a = r[p]
    b = r[q]
    c = r[s]
    F1 = r[F1].subs(x(t), u).subs(y(t), v).subs(z(t), w)
    F2 = r[F2].subs(x(t), u).subs(y(t), v).subs(z(t), w)
    F3 = r[F3].subs(x(t), u).subs(y(t), v).subs(z(t), w)
    x_yz = (C1 * v ** (-b) * w ** (-c)) ** (-a)
    y_zx = (C1 * w ** (-c) * u ** (-a)) ** (-b)
    z_xy = (C1 * u ** (-a) * v ** (-b)) ** (-c)
    y_x = dsolve(diff(fv(u), u) - (v * (a * F3 - c * F1) / (u * (c * F2 - b * F3))).subs(w, z_xy).subs(v, fv(u))).rhs
    z_x = dsolve(diff(fw(u), u) - (w * (b * F1 - a * F2) / (u * (c * F2 - b * F3))).subs(v, y_zx).subs(w, fw(u))).rhs
    z_y = dsolve(diff(fw(v), v) - (w * (b * F1 - a * F2) / (v * (a * F3 - c * F1))).subs(u, x_yz).subs(w, fw(v))).rhs
    x_y = dsolve(diff(fu(v), v) - (u * (c * F2 - b * F3) / (v * (a * F3 - c * F1))).subs(w, z_xy).subs(u, fu(v))).rhs
    y_z = dsolve(diff(fv(w), w) - (v * (a * F3 - c * F1) / (w * (b * F1 - a * F2))).subs(u, x_yz).subs(v, fv(w))).rhs
    x_z = dsolve(diff(fu(w), w) - (u * (c * F2 - b * F3) / (w * (b * F1 - a * F2))).subs(v, y_zx).subs(u, fu(w))).rhs
    sol1 = dsolve(diff(fu(t), t) - (u * (c * F2 - b * F3)).subs(v, y_x).subs(w, z_x).subs(u, fu(t))).rhs
    sol2 = dsolve(diff(fv(t), t) - (v * (a * F3 - c * F1)).subs(u, x_y).subs(w, z_y).subs(v, fv(t))).rhs
    sol3 = dsolve(diff(fw(t), t) - (w * (b * F1 - a * F2)).subs(u, x_z).subs(v, y_z).subs(w, fw(t))).rhs
    return [sol1, sol2, sol3]
#: sympy.solvers.ode.riccati
from sympy.core.add import Add as Add
from sympy.polys.polytools import Poly as Poly
def compute_m_ybar(x, poles, choice, N):
    ybar = 0
    m = Poly(choice[-1][-1], x, extension=True)
    dybar = []
    for i, polei in enumerate(poles):
        for j, cij in enumerate(choice[i]):
            dybar.append(cij / (x - polei) ** (j + 1))
        m -= Poly(choice[i][0], x, extension=True)
    ybar += Add(*dybar)
    for i in range(N + 1):
        ybar += choice[-1][i] * x ** i
    return (m.expr, ybar)
#: sympy.solvers.ode.single
from sympy.core.function import Function as Function
from sympy.solvers.ode.single import S
from sympy.core.symbol import Symbol as Symbol
from sympy.core.symbol import Wild as Wild
from sympy.utilities.iterables import numbered_symbols as numbered_symbols
def AlmostLinear___wilds(self, f, x, order):
    P = Wild('P', exclude=[f(x).diff(x)])
    Q = Wild('Q', exclude=[f(x).diff(x)])
    return (P, Q)
def Bernoulli___wilds(self, f, x, order):
    P = Wild('P', exclude=[f(x)])
    Q = Wild('Q', exclude=[f(x)])
    n = Wild('n', exclude=[x, f(x), f(x).diff(x)])
    return (P, Q, n)
def FirstExact___wilds(self, f, x, order):
    P = Wild('P', exclude=[f(x).diff(x)])
    Q = Wild('Q', exclude=[f(x).diff(x)])
    return (P, Q)
def FirstLinear___wilds(self, f, x, order):
    P = Wild('P', exclude=[f(x)])
    Q = Wild('Q', exclude=[f(x), f(x).diff(x)])
    return (P, Q)
def HomogeneousCoeffSubsDepDivIndep___wilds(self, f, x, order):
    d = Wild('d', exclude=[f(x).diff(x), f(x).diff(x, 2)])
    e = Wild('e', exclude=[f(x).diff(x)])
    return (d, e)
def HomogeneousCoeffSubsIndepDivDep___wilds(self, f, x, order):
    d = Wild('d', exclude=[f(x).diff(x), f(x).diff(x, 2)])
    e = Wild('e', exclude=[f(x).diff(x)])
    return (d, e)
def LinearCoefficients___wilds(self, f, x, order):
    d = Wild('d', exclude=[f(x).diff(x), f(x).diff(x, 2)])
    e = Wild('e', exclude=[f(x).diff(x)])
    return (d, e)
def Liouville___wilds(self, f, x, order):
    d = Wild('d', exclude=[f(x).diff(x), f(x).diff(x, 2)])
    e = Wild('e', exclude=[f(x).diff(x)])
    k = Wild('k', exclude=[f(x).diff(x)])
    return (d, e, k)
def RationalRiccati___wilds(self, f, x, order):
    b0 = Wild('b0', exclude=[f(x), f(x).diff(x)])
    b1 = Wild('b1', exclude=[f(x), f(x).diff(x)])
    b2 = Wild('b2', exclude=[f(x), f(x).diff(x)])
    return (b0, b1, b2)
def RiccatiSpecial___wilds(self, f, x, order):
    a = Wild('a', exclude=[x, f(x), f(x).diff(x), 0])
    b = Wild('b', exclude=[x, f(x), f(x).diff(x), 0])
    c = Wild('c', exclude=[x, f(x), f(x).diff(x)])
    d = Wild('d', exclude=[x, f(x), f(x).diff(x)])
    return (a, b, c, d)
def SecondNonlinearAutonomousConserved___wilds(self, f, x, order):
    fy = Wild('fy', exclude=[0, f(x).diff(x), f(x).diff(x, 2)])
    return (fy,)
def Separable___wilds(self, f, x, order):
    d = Wild('d', exclude=[f(x).diff(x), f(x).diff(x, 2)])
    e = Wild('e', exclude=[f(x).diff(x)])
    return (d, e)
def SingleODEProblem__iter_numbered_constants(self, start=1, prefix='C'):
    atom_set = self.eq.free_symbols
    func_set = self.eq.atoms(Function)
    if func_set:
        atom_set |= {Symbol(str(f.func)) for f in func_set}
    return numbered_symbols(start=start, prefix=prefix, exclude=atom_set)
def SinglePatternODESolver__wilds(self):
    prob = self.ode_problem
    f = prob.func.func
    x = prob.sym
    order = prob.order
    return self._wilds(f, x, order)
def SinglePatternODESolver__wilds_match(self):
    match = self._wilds_match
    return [match.get(w, S.Zero) for w in self.wilds()]
#: sympy.stats.compound_rv
def CompoundPSpace__set(self):
    return self.distribution.set
def CompoundPSpace__symbol(self):
    return self.args[0]
#: sympy.stats.crv
from sympy.functions.special.delta_functions import DiracDelta as DiracDelta
from sympy.core.symbol import Dummy as Dummy
from sympy.stats.crv import I
from sympy.core.function import Lambda as Lambda
from sympy.functions.elementary.piecewise import Piecewise as Piecewise
from sympy.functions.elementary.exponential import exp as exp
from sympy.integrals.integrals import integrate as integrate
from sympy.stats.crv import oo
from sympy.solvers.solveset import solveset as solveset
from sympy.core.symbol import symbols as symbols
def SingleContinuousPSpace__sample(self, size=(), library='scipy', seed=None):
    return {self.value: self.distribution.sample(size, library=library, seed=seed)}
def ContinuousPSpace__compute_cdf(self, expr, **kwargs):
    if not self.domain.set.is_Interval:
        raise ValueError('CDF not well defined on multivariate expressions')
    d = self.compute_density(expr, **kwargs)
    x, z = symbols('x, z', real=True, cls=Dummy)
    left_bound = self.domain.set.start
    cdf = integrate(d(x), (x, left_bound, z), **kwargs)
    cdf = Piecewise((cdf, z >= left_bound), (0, True))
    return Lambda(z, cdf)
def ContinuousPSpace__compute_characteristic_function(self, expr, **kwargs):
    if not self.domain.set.is_Interval:
        raise NotImplementedError('Characteristic function of multivariate expressions not implemented')
    d = self.compute_density(expr, **kwargs)
    x, t = symbols('x, t', real=True, cls=Dummy)
    cf = integrate(exp(I * t * x) * d(x), (x, -oo, oo), **kwargs)
    return Lambda(t, cf)
def ContinuousPSpace__compute_density(self, expr, **kwargs):
    if expr in self.values:
        randomsymbols = tuple(set(self.values) - frozenset([expr]))
        symbols = tuple((rs.symbol for rs in randomsymbols))
        pdf = self.domain.compute_expectation(self.pdf, symbols, **kwargs)
        return Lambda(expr.symbol, pdf)
    z = Dummy('z', real=True)
    return Lambda(z, self.compute_expectation(DiracDelta(expr - z), **kwargs))
def ContinuousPSpace__compute_moment_generating_function(self, expr, **kwargs):
    if not self.domain.set.is_Interval:
        raise NotImplementedError('Moment generating function of multivariate expressions not implemented')
    d = self.compute_density(expr, **kwargs)
    x, t = symbols('x, t', real=True, cls=Dummy)
    mgf = integrate(exp(t * x) * d(x), (x, -oo, oo), **kwargs)
    return Lambda(t, mgf)
def ContinuousPSpace__compute_quantile(self, expr, **kwargs):
    if not self.domain.set.is_Interval:
        raise ValueError('Quantile not well defined on multivariate expressions')
    d = self.compute_cdf(expr, **kwargs)
    x = Dummy('x', real=True)
    p = Dummy('p', positive=True)
    quantile = solveset(d(x) - p, x, self.set)
    return Lambda(p, quantile)
#: sympy.stats.drv
from sympy.sets.sets import FiniteSet as FiniteSet
from sympy.core.function import Lambda as Lambda
from sympy.sets.fancysets import Range as Range
from sympy.sets.sets import Union as Union
from sympy.concrete.summations import summation as summation
from sympy.core.symbol import symbols as symbols
def DiscretePSpace__eval_prob(self, _domain):
    sym = list(self.symbols)[0]
    if isinstance(_domain, Range):
        n = symbols('n', integer=True)
        inf, sup, step = (r for r in _domain.args)
        summand = self.pdf.replace(sym, n * step)
        rv = summation(summand, (n, inf / step, sup / step - 1)).doit()
        return rv
    elif isinstance(_domain, FiniteSet):
        pdf = Lambda(sym, self.pdf)
        rv = sum((pdf(x) for x in _domain))
        return rv
    elif isinstance(_domain, Union):
        rv = sum((self.eval_prob(x) for x in _domain.args))
        return rv
def SingleDiscretePSpace__sample(self, size=(), library='scipy', seed=None):
    return {self.value: self.distribution.sample(size, library=library, seed=seed)}
#: sympy.stats.frv
from sympy.sets.sets import FiniteSet as FiniteSet
from sympy.stats.frv import S
from sympy.core.sympify import sympify as sympify
def FinitePSpace__prob_of(self, elem):
    elem = sympify(elem)
    density = self._density
    if isinstance(list(density.keys())[0], FiniteSet):
        return density.get(elem, S.Zero)
    return density.get(tuple(elem)[0][1], S.Zero)
def FinitePSpace__sample(self, size=(), library='scipy', seed=None):
    return {self.value: self.distribution.sample(size, library, seed)}
def SingleFiniteDistribution__items(self):
    return self.dict.items
def SingleFinitePSpace___density(self):
    return {FiniteSet((self.symbol, val)): prob for val, prob in self.distribution.dict.items()}
#: sympy.stats.joint_rv
from sympy.stats.rv import ProductDomain as ProductDomain
from sympy.stats.rv import RandomSymbol as RandomSymbol
from sympy.external.importtools import import_module as import_module
from sympy.matrices.dense import list2numpy as list2numpy
from sympy.matrices.dense import matrix2numpy as matrix2numpy
from sympy.stats.joint_rv import prod
class SampleJointScipy:

    def __new__(cls, dist, size, seed=None):
        return cls._sample_scipy(dist, size, seed)

    @classmethod
    def _sample_scipy(cls, dist, size, seed):
        import numpy
        if seed is None or isinstance(seed, int):
            rand_state = numpy.random.default_rng(seed=seed)
        else:
            rand_state = seed
        from scipy import stats as scipy_stats
        scipy_rv_map = {'MultivariateNormalDistribution': lambda dist, size: scipy_stats.multivariate_normal.rvs(mean=matrix2numpy(dist.mu).flatten(), cov=matrix2numpy(dist.sigma), size=size, random_state=rand_state), 'MultivariateBetaDistribution': lambda dist, size: scipy_stats.dirichlet.rvs(alpha=list2numpy(dist.alpha, float).flatten(), size=size, random_state=rand_state), 'MultinomialDistribution': lambda dist, size: scipy_stats.multinomial.rvs(n=int(dist.n), p=list2numpy(dist.p, float).flatten(), size=size, random_state=rand_state)}
        sample_shape = {'MultivariateNormalDistribution': lambda dist: matrix2numpy(dist.mu).flatten().shape, 'MultivariateBetaDistribution': lambda dist: list2numpy(dist.alpha).flatten().shape, 'MultinomialDistribution': lambda dist: list2numpy(dist.p).flatten().shape}
        dist_list = scipy_rv_map.keys()
        if dist.__class__.__name__ not in dist_list:
            return None
        samples = scipy_rv_map[dist.__class__.__name__](dist, size)
        return samples.reshape(size + sample_shape[dist.__class__.__name__](dist))
class SampleJointNumpy:

    def __new__(cls, dist, size, seed=None):
        return cls._sample_numpy(dist, size, seed)

    @classmethod
    def _sample_numpy(cls, dist, size, seed):
        import numpy
        if seed is None or isinstance(seed, int):
            rand_state = numpy.random.default_rng(seed=seed)
        else:
            rand_state = seed
        numpy_rv_map = {'MultivariateNormalDistribution': lambda dist, size: rand_state.multivariate_normal(mean=matrix2numpy(dist.mu, float).flatten(), cov=matrix2numpy(dist.sigma, float), size=size), 'MultivariateBetaDistribution': lambda dist, size: rand_state.dirichlet(alpha=list2numpy(dist.alpha, float).flatten(), size=size), 'MultinomialDistribution': lambda dist, size: rand_state.multinomial(n=int(dist.n), pvals=list2numpy(dist.p, float).flatten(), size=size)}
        sample_shape = {'MultivariateNormalDistribution': lambda dist: matrix2numpy(dist.mu).flatten().shape, 'MultivariateBetaDistribution': lambda dist: list2numpy(dist.alpha).flatten().shape, 'MultinomialDistribution': lambda dist: list2numpy(dist.p).flatten().shape}
        dist_list = numpy_rv_map.keys()
        if dist.__class__.__name__ not in dist_list:
            return None
        samples = numpy_rv_map[dist.__class__.__name__](dist, prod(size))
        return samples.reshape(size + sample_shape[dist.__class__.__name__](dist))
class SampleJointPymc:

    def __new__(cls, dist, size, seed=None):
        return cls._sample_pymc(dist, size, seed)

    @classmethod
    def _sample_pymc(cls, dist, size, seed):
        try:
            import pymc
        except ImportError:
            import pymc3 as pymc
        pymc_rv_map = {'MultivariateNormalDistribution': lambda dist: pymc.MvNormal('X', mu=matrix2numpy(dist.mu, float).flatten(), cov=matrix2numpy(dist.sigma, float), shape=(1, dist.mu.shape[0])), 'MultivariateBetaDistribution': lambda dist: pymc.Dirichlet('X', a=list2numpy(dist.alpha, float).flatten()), 'MultinomialDistribution': lambda dist: pymc.Multinomial('X', n=int(dist.n), p=list2numpy(dist.p, float).flatten(), shape=(1, len(dist.p)))}
        sample_shape = {'MultivariateNormalDistribution': lambda dist: matrix2numpy(dist.mu).flatten().shape, 'MultivariateBetaDistribution': lambda dist: list2numpy(dist.alpha).flatten().shape, 'MultinomialDistribution': lambda dist: list2numpy(dist.p).flatten().shape}
        dist_list = pymc_rv_map.keys()
        if dist.__class__.__name__ not in dist_list:
            return None
        import logging
        logging.getLogger('pymc3').setLevel(logging.ERROR)
        with pymc.Model():
            pymc_rv_map[dist.__class__.__name__](dist)
            samples = pymc.sample(draws=prod(size), chains=1, progressbar=False, random_seed=seed, return_inferencedata=False, compute_convergence_checks=False)[:]['X']
        return samples.reshape(size + sample_shape[dist.__class__.__name__](dist))
_get_sample_class_jrv = {'scipy': SampleJointScipy, 'pymc3': SampleJointPymc, 'pymc': SampleJointPymc, 'numpy': SampleJointNumpy}
def JointDistribution__domain(self):
    return ProductDomain(self.symbols)
def JointDistribution__sample(self, size=(), library='scipy', seed=None):
    libraries = ('scipy', 'numpy', 'pymc3', 'pymc')
    if library not in libraries:
        raise NotImplementedError('Sampling from %s is not supported yet.' % str(library))
    if not import_module(library):
        raise ValueError('Failed to import %s' % library)
    samps = _get_sample_class_jrv[library](self, size, seed=seed)
    if samps is not None:
        return samps
    raise NotImplementedError('Sampling for %s is not currently implemented from %s' % (self.__class__.__name__, library))
def JointPSpace__sample(self, size=(), library='scipy', seed=None):
    return {RandomSymbol(self.symbol, self): self.distribution.sample(size, library=library, seed=seed)}
def MarginalDistribution__compute_pdf(self, expr, rvs):
    for rv in rvs:
        lpdf = 1
        if isinstance(rv, RandomSymbol):
            lpdf = rv.pspace.pdf
        expr = self.marginalise_out(expr * lpdf, rv)
    return expr
#: sympy.stats.joint_rv_types
from sympy.stats.rv import _value_check as _value_check
def GeneralizedMultivariateLogGammaDistribution__check(self, delta, v, l, mu):
    _value_check((delta >= 0, delta <= 1), 'delta must be in range [0, 1].')
    _value_check(v > 0, 'v must be positive')
    for lk in l:
        _value_check(lk > 0, 'lamda must be a positive vector.')
    for muk in mu:
        _value_check(muk > 0, 'mu must be a positive vector.')
    _value_check(len(l) > 1, 'the distribution should have at least two random variables.')
#: sympy.stats.matrix_distributions
from sympy.external.importtools import import_module as import_module
from sympy.matrices.dense import matrix2numpy as matrix2numpy
from sympy.stats.matrix_distributions import prod
class SampleMatrixScipy:

    def __new__(cls, dist, size, seed=None):
        return cls._sample_scipy(dist, size, seed)

    @classmethod
    def _sample_scipy(cls, dist, size, seed):
        from scipy import stats as scipy_stats
        import numpy
        scipy_rv_map = {'WishartDistribution': lambda dist, size, rand_state: scipy_stats.wishart.rvs(df=int(dist.n), scale=matrix2numpy(dist.scale_matrix, float), size=size), 'MatrixNormalDistribution': lambda dist, size, rand_state: scipy_stats.matrix_normal.rvs(mean=matrix2numpy(dist.location_matrix, float), rowcov=matrix2numpy(dist.scale_matrix_1, float), colcov=matrix2numpy(dist.scale_matrix_2, float), size=size, random_state=rand_state)}
        sample_shape = {'WishartDistribution': lambda dist: dist.scale_matrix.shape, 'MatrixNormalDistribution': lambda dist: dist.location_matrix.shape}
        dist_list = scipy_rv_map.keys()
        if dist.__class__.__name__ not in dist_list:
            return None
        if seed is None or isinstance(seed, int):
            rand_state = numpy.random.default_rng(seed=seed)
        else:
            rand_state = seed
        samp = scipy_rv_map[dist.__class__.__name__](dist, prod(size), rand_state)
        return samp.reshape(size + sample_shape[dist.__class__.__name__](dist))
class SampleMatrixNumpy:

    def __new__(cls, dist, size, seed=None):
        return cls._sample_numpy(dist, size, seed)

    @classmethod
    def _sample_numpy(cls, dist, size, seed):
        numpy_rv_map = {}
        sample_shape = {}
        dist_list = numpy_rv_map.keys()
        if dist.__class__.__name__ not in dist_list:
            return None
        import numpy
        if seed is None or isinstance(seed, int):
            rand_state = numpy.random.default_rng(seed=seed)
        else:
            rand_state = seed
        samp = numpy_rv_map[dist.__class__.__name__](dist, prod(size), rand_state)
        return samp.reshape(size + sample_shape[dist.__class__.__name__](dist))
class SampleMatrixPymc:

    def __new__(cls, dist, size, seed=None):
        return cls._sample_pymc(dist, size, seed)

    @classmethod
    def _sample_pymc(cls, dist, size, seed):
        try:
            import pymc
        except ImportError:
            import pymc3 as pymc
        pymc_rv_map = {'MatrixNormalDistribution': lambda dist: pymc.MatrixNormal('X', mu=matrix2numpy(dist.location_matrix, float), rowcov=matrix2numpy(dist.scale_matrix_1, float), colcov=matrix2numpy(dist.scale_matrix_2, float), shape=dist.location_matrix.shape), 'WishartDistribution': lambda dist: pymc.WishartBartlett('X', nu=int(dist.n), S=matrix2numpy(dist.scale_matrix, float))}
        sample_shape = {'WishartDistribution': lambda dist: dist.scale_matrix.shape, 'MatrixNormalDistribution': lambda dist: dist.location_matrix.shape}
        dist_list = pymc_rv_map.keys()
        if dist.__class__.__name__ not in dist_list:
            return None
        import logging
        logging.getLogger('pymc').setLevel(logging.ERROR)
        with pymc.Model():
            pymc_rv_map[dist.__class__.__name__](dist)
            samps = pymc.sample(draws=prod(size), chains=1, progressbar=False, random_seed=seed, return_inferencedata=False, compute_convergence_checks=False)['X']
        return samps.reshape(size + sample_shape[dist.__class__.__name__](dist))
_get_sample_class_matrixrv = {'scipy': SampleMatrixScipy, 'pymc3': SampleMatrixPymc, 'pymc': SampleMatrixPymc, 'numpy': SampleMatrixNumpy}
def MatrixDistribution__sample(self, size=(), library='scipy', seed=None):
    libraries = ['scipy', 'numpy', 'pymc3', 'pymc']
    if library not in libraries:
        raise NotImplementedError('Sampling from %s is not supported yet.' % str(library))
    if not import_module(library):
        raise ValueError('Failed to import %s' % library)
    samps = _get_sample_class_matrixrv[library](self, size, seed)
    if samps is not None:
        return samps
    raise NotImplementedError('Sampling for %s is not currently implemented from %s' % (self.__class__.__name__, library))
def MatrixPSpace__sample(self, size=(), library='scipy', seed=None):
    return {self.value: self.distribution.sample(size, library=library, seed=seed)}
#: sympy.stats.random_matrix_models
from sympy.stats.rv import Density as Density
def RandomMatrixEnsembleModel__density(self, expr):
    return Density(expr)
#: sympy.stats.rv
from sympy.core.add import Add as Add
from sympy.logic.boolalg import And as And
from sympy.stats.rv import RandomSymbol
from sympy.stats.rv import S
from sympy.core.containers import Tuple as Tuple
from sympy.utilities.decorator import doctest_depends_on as doctest_depends_on
from sympy.external.importtools import import_module as import_module
from sympy.utilities.lambdify import lambdify as lambdify
from sympy.stats.rv import prod
from sympy.stats.rv import pspace
from sympy.utilities.exceptions import sympy_deprecation_warning as sympy_deprecation_warning
@doctest_depends_on(modules=('scipy',))
def sample(expr, condition=None, size=(), library='scipy', numsamples=1, seed=None, **kwargs):
    iterator = sample_iter(expr, condition, size=size, library=library, numsamples=numsamples, seed=seed)
    if numsamples != 1:
        sympy_deprecation_warning(f'\n            The numsamples parameter to sympy.stats.sample() is deprecated.\n            Either use a list comprehension, like\n\n            [sample(...) for i in range({numsamples})]\n\n            or add a dimension to size, like\n\n            sample(..., size={(numsamples,) + size})\n            ', deprecated_since_version='1.9', active_deprecations_target='deprecated-sympy-stats-numsamples')
        return [next(iterator) for i in range(numsamples)]
    return next(iterator)
def sample_iter(expr, condition=None, size=(), library='scipy', numsamples=S.Infinity, seed=None, **kwargs):
    from sympy.stats.joint_rv import JointRandomSymbol
    if not import_module(library):
        raise ValueError('Failed to import %s' % library)
    if condition is not None:
        ps = pspace(Tuple(expr, condition))
    else:
        ps = pspace(expr)
    rvs = list(ps.values)
    if isinstance(expr, JointRandomSymbol):
        expr = expr.subs({expr: RandomSymbol(expr.symbol, expr.pspace)})
    else:
        sub = {}
        for arg in expr.args:
            if isinstance(arg, JointRandomSymbol):
                sub[arg] = RandomSymbol(arg.symbol, arg.pspace)
        expr = expr.subs(sub)

    def fn_subs(*args):
        return expr.subs(dict(zip(rvs, args)))

    def given_fn_subs(*args):
        if condition is not None:
            return condition.subs(dict(zip(rvs, args)))
        return False
    if library in ('pymc', 'pymc3'):
        fn = lambdify(rvs, expr, **kwargs)
    else:
        fn = lambdify(rvs, expr, modules=library, **kwargs)
    if condition is not None:
        given_fn = lambdify(rvs, condition, **kwargs)

    def return_generator_infinite():
        count = 0
        _size = (1,) + ((size,) if isinstance(size, int) else size)
        while count < numsamples:
            d = ps.sample(size=_size, library=library, seed=seed)
            args = [d[rv][0] for rv in rvs]
            if condition is not None:
                try:
                    gd = given_fn(*args)
                except (NameError, TypeError):
                    gd = given_fn_subs(*args)
                if gd != True and gd != False:
                    raise ValueError('Conditions must not contain free symbols')
                if not gd:
                    continue
            yield fn(*args)
            count += 1

    def return_generator_finite():
        faulty = True
        while faulty:
            d = ps.sample(size=(numsamples,) + ((size,) if isinstance(size, int) else size), library=library, seed=seed)
            faulty = False
            count = 0
            while count < numsamples and (not faulty):
                args = [d[rv][count] for rv in rvs]
                if condition is not None:
                    try:
                        gd = given_fn(*args)
                    except (NameError, TypeError):
                        gd = given_fn_subs(*args)
                    if gd != True and gd != False:
                        raise ValueError('Conditions must not contain free symbols')
                    if not gd:
                        faulty = True
                count += 1
        count = 0
        while count < numsamples:
            args = [d[rv][count] for rv in rvs]
            try:
                yield fn(*args)
            except (NameError, TypeError):
                yield fn_subs(*args)
            count += 1
    if numsamples is S.Infinity:
        return return_generator_infinite()
    return return_generator_finite()
def sample_iter_lambdify(expr, condition=None, size=(), numsamples=S.Infinity, seed=None, **kwargs):
    return sample_iter(expr, condition=condition, size=size, numsamples=numsamples, seed=seed, **kwargs)
def sample_iter_subs(expr, condition=None, size=(), numsamples=S.Infinity, seed=None, **kwargs):
    return sample_iter(expr, condition=condition, size=size, numsamples=numsamples, seed=seed, **kwargs)
def sampling_P(condition, given_condition=None, library='scipy', numsamples=1, evalf=True, seed=None, **kwargs):
    count_true = 0
    count_false = 0
    samples = sample_iter(condition, given_condition, library=library, numsamples=numsamples, seed=seed, **kwargs)
    for sample in samples:
        if sample:
            count_true += 1
        else:
            count_false += 1
    result = S(count_true) / numsamples
    if evalf:
        return result.evalf()
    else:
        return result
def sampling_E(expr, given_condition=None, library='scipy', numsamples=1, evalf=True, seed=None, **kwargs):
    samples = list(sample_iter(expr, given_condition, library=library, numsamples=numsamples, seed=seed, **kwargs))
    result = Add(*samples) / numsamples
    if evalf:
        return result.evalf()
    else:
        return result
def sampling_density(expr, given_condition=None, library='scipy', numsamples=1, seed=None, **kwargs):
    results = {}
    for result in sample_iter(expr, given_condition, library=library, numsamples=numsamples, seed=seed, **kwargs):
        results[result] = results.get(result, 0) + 1
    return results
def ConditionalDomain__as_boolean(self):
    return And(self.fulldomain.as_boolean(), self.condition)
def Distribution__sample(self, size=(), library='scipy', seed=None):
    module = import_module(library)
    if library in {'scipy', 'numpy', 'pymc3', 'pymc'} and module is None:
        raise ValueError('Failed to import %s' % library)
    if library == 'scipy':
        from sympy.stats.sampling.sample_scipy import do_sample_scipy
        import numpy
        if seed is None or isinstance(seed, int):
            rand_state = numpy.random.default_rng(seed=seed)
        else:
            rand_state = seed
        samps = do_sample_scipy(self, size, rand_state)
    elif library == 'numpy':
        from sympy.stats.sampling.sample_numpy import do_sample_numpy
        import numpy
        if seed is None or isinstance(seed, int):
            rand_state = numpy.random.default_rng(seed=seed)
        else:
            rand_state = seed
        _size = None if size == () else size
        samps = do_sample_numpy(self, _size, rand_state)
    elif library in ('pymc', 'pymc3'):
        from sympy.stats.sampling.sample_pymc import do_sample_pymc
        import logging
        logging.getLogger('pymc').setLevel(logging.ERROR)
        try:
            import pymc
        except ImportError:
            import pymc3 as pymc
        with pymc.Model():
            if do_sample_pymc(self) is not None:
                samps = pymc.sample(draws=prod(size), chains=1, compute_convergence_checks=False, progressbar=False, random_seed=seed, return_inferencedata=False)[:]['X']
                samps = samps.reshape(size)
            else:
                samps = None
    else:
        raise NotImplementedError('Sampling from %s is not supported yet.' % str(library))
    if samps is not None:
        return samps
    raise NotImplementedError('Sampling for %s is not currently implemented from %s' % (self, library))
def IndependentProductPSpace__sample(self, size=(), library='scipy', seed=None):
    return {k: v for space in self.spaces for k, v in space.sample(size=size, library=library, seed=seed).items()}
def PSpace__sample(self, size=(), library='scipy', seed=None):
    raise NotImplementedError()
#: sympy.stats.sampling.sample_numpy
from sympy.stats.crv_types import BetaDistribution as BetaDistribution
from sympy.stats.frv_types import BinomialDistribution as BinomialDistribution
from sympy.stats.crv_types import ChiSquaredDistribution as ChiSquaredDistribution
from sympy.stats.crv_types import ExponentialDistribution as ExponentialDistribution
from sympy.stats.crv_types import FDistributionDistribution as FDistributionDistribution
from sympy.stats.crv_types import GammaDistribution as GammaDistribution
from sympy.stats.drv_types import GeometricDistribution as GeometricDistribution
from sympy.stats.crv_types import GumbelDistribution as GumbelDistribution
from sympy.stats.frv_types import HypergeometricDistribution as HypergeometricDistribution
from sympy.stats.crv_types import LaplaceDistribution as LaplaceDistribution
from sympy.stats.crv_types import LogNormalDistribution as LogNormalDistribution
from sympy.stats.crv_types import LogisticDistribution as LogisticDistribution
from sympy.stats.crv_types import NormalDistribution as NormalDistribution
from sympy.stats.crv_types import ParetoDistribution as ParetoDistribution
from sympy.stats.drv_types import PoissonDistribution as PoissonDistribution
from sympy.stats.crv_types import RayleighDistribution as RayleighDistribution
from sympy.stats.crv_types import TriangularDistribution as TriangularDistribution
from sympy.stats.crv_types import UniformDistribution as UniformDistribution
from sympy.stats.drv_types import ZetaDistribution as ZetaDistribution
from functools import singledispatch as singledispatch
from sympy.external import import_module
numpy = import_module('numpy')
@singledispatch
def do_sample_numpy(dist, size, rand_state):
    return None
@do_sample_numpy.register(BetaDistribution)
def _(dist, size, rand_state):
    return rand_state.beta(a=float(dist.alpha), b=float(dist.beta), size=size)
@do_sample_numpy.register(ChiSquaredDistribution)
def _(dist, size, rand_state):
    return rand_state.chisquare(df=float(dist.k), size=size)
@do_sample_numpy.register(ExponentialDistribution)
def _(dist, size, rand_state):
    return rand_state.exponential(1 / float(dist.rate), size=size)
@do_sample_numpy.register(FDistributionDistribution)
def _(dist, size, rand_state):
    return rand_state.f(dfnum=float(dist.d1), dfden=float(dist.d2), size=size)
@do_sample_numpy.register(GammaDistribution)
def _(dist, size, rand_state):
    return rand_state.gamma(shape=float(dist.k), scale=float(dist.theta), size=size)
@do_sample_numpy.register(GumbelDistribution)
def _(dist, size, rand_state):
    return rand_state.gumbel(loc=float(dist.mu), scale=float(dist.beta), size=size)
@do_sample_numpy.register(LaplaceDistribution)
def _(dist, size, rand_state):
    return rand_state.laplace(loc=float(dist.mu), scale=float(dist.b), size=size)
@do_sample_numpy.register(LogisticDistribution)
def _(dist, size, rand_state):
    return rand_state.logistic(loc=float(dist.mu), scale=float(dist.s), size=size)
@do_sample_numpy.register(LogNormalDistribution)
def _(dist, size, rand_state):
    return rand_state.lognormal(mean=float(dist.mean), sigma=float(dist.std), size=size)
@do_sample_numpy.register(NormalDistribution)
def _(dist, size, rand_state):
    return rand_state.normal(loc=float(dist.mean), scale=float(dist.std), size=size)
@do_sample_numpy.register(RayleighDistribution)
def _(dist, size, rand_state):
    return rand_state.rayleigh(scale=float(dist.sigma), size=size)
@do_sample_numpy.register(ParetoDistribution)
def _(dist, size, rand_state):
    return (numpy.random.pareto(a=float(dist.alpha), size=size) + 1) * float(dist.xm)
@do_sample_numpy.register(TriangularDistribution)
def _(dist, size, rand_state):
    return rand_state.triangular(left=float(dist.a), mode=float(dist.b), right=float(dist.c), size=size)
@do_sample_numpy.register(UniformDistribution)
def _(dist, size, rand_state):
    return rand_state.uniform(low=float(dist.left), high=float(dist.right), size=size)
@do_sample_numpy.register(GeometricDistribution)
def _(dist, size, rand_state):
    return rand_state.geometric(p=float(dist.p), size=size)
@do_sample_numpy.register(PoissonDistribution)
def _(dist, size, rand_state):
    return rand_state.poisson(lam=float(dist.lamda), size=size)
@do_sample_numpy.register(ZetaDistribution)
def _(dist, size, rand_state):
    return rand_state.zipf(a=float(dist.s), size=size)
@do_sample_numpy.register(BinomialDistribution)
def _(dist, size, rand_state):
    return rand_state.binomial(n=int(dist.n), p=float(dist.p), size=size)
@do_sample_numpy.register(HypergeometricDistribution)
def _(dist, size, rand_state):
    return rand_state.hypergeometric(ngood=int(dist.N), nbad=int(dist.m), nsample=int(dist.n), size=size)
#: sympy.stats.sampling.sample_pymc
from sympy.stats.frv_types import BernoulliDistribution as BernoulliDistribution
from sympy.stats.crv_types import BetaDistribution as BetaDistribution
from sympy.stats.frv_types import BinomialDistribution as BinomialDistribution
from sympy.stats.crv_types import CauchyDistribution as CauchyDistribution
from sympy.stats.crv_types import ChiSquaredDistribution as ChiSquaredDistribution
from sympy.stats.crv_types import ExponentialDistribution as ExponentialDistribution
from sympy.stats.crv_types import GammaDistribution as GammaDistribution
from sympy.stats.crv_types import GaussianInverseDistribution as GaussianInverseDistribution
from sympy.stats.drv_types import GeometricDistribution as GeometricDistribution
from sympy.stats.crv_types import LogNormalDistribution as LogNormalDistribution
from sympy.stats.drv_types import NegativeBinomialDistribution as NegativeBinomialDistribution
from sympy.stats.crv_types import NormalDistribution as NormalDistribution
from sympy.stats.crv_types import ParetoDistribution as ParetoDistribution
from sympy.stats.drv_types import PoissonDistribution as PoissonDistribution
from sympy.stats.crv_types import UniformDistribution as UniformDistribution
from sympy.stats.sampling.sample_pymc import pymc
from functools import singledispatch as singledispatch
@singledispatch
def do_sample_pymc(dist):
    return None
@do_sample_pymc.register(BetaDistribution)
def _(dist):
    return pymc.Beta('X', alpha=float(dist.alpha), beta=float(dist.beta))
@do_sample_pymc.register(CauchyDistribution)
def _(dist):
    return pymc.Cauchy('X', alpha=float(dist.x0), beta=float(dist.gamma))
@do_sample_pymc.register(ChiSquaredDistribution)
def _(dist):
    return pymc.ChiSquared('X', nu=float(dist.k))
@do_sample_pymc.register(ExponentialDistribution)
def _(dist):
    return pymc.Exponential('X', lam=float(dist.rate))
@do_sample_pymc.register(GammaDistribution)
def _(dist):
    return pymc.Gamma('X', alpha=float(dist.k), beta=1 / float(dist.theta))
@do_sample_pymc.register(LogNormalDistribution)
def _(dist):
    return pymc.Lognormal('X', mu=float(dist.mean), sigma=float(dist.std))
@do_sample_pymc.register(NormalDistribution)
def _(dist):
    return pymc.Normal('X', float(dist.mean), float(dist.std))
@do_sample_pymc.register(GaussianInverseDistribution)
def _(dist):
    return pymc.Wald('X', mu=float(dist.mean), lam=float(dist.shape))
@do_sample_pymc.register(ParetoDistribution)
def _(dist):
    return pymc.Pareto('X', alpha=float(dist.alpha), m=float(dist.xm))
@do_sample_pymc.register(UniformDistribution)
def _(dist):
    return pymc.Uniform('X', lower=float(dist.left), upper=float(dist.right))
@do_sample_pymc.register(GeometricDistribution)
def _(dist):
    return pymc.Geometric('X', p=float(dist.p))
@do_sample_pymc.register(NegativeBinomialDistribution)
def _(dist):
    return pymc.NegativeBinomial('X', mu=float(dist.p * dist.r / (1 - dist.p)), alpha=float(dist.r))
@do_sample_pymc.register(PoissonDistribution)
def _(dist):
    return pymc.Poisson('X', mu=float(dist.lamda))
@do_sample_pymc.register(BernoulliDistribution)
def _(dist):
    return pymc.Bernoulli('X', p=float(dist.p))
@do_sample_pymc.register(BinomialDistribution)
def _(dist):
    return pymc.Binomial('X', n=int(dist.n), p=float(dist.p))
#: sympy.stats.sampling.sample_scipy
from sympy.stats.crv_types import BetaDistribution as BetaDistribution
from sympy.stats.crv_types import CauchyDistribution as CauchyDistribution
from sympy.stats.crv_types import ChiSquaredDistribution as ChiSquaredDistribution
from sympy.stats.drv_types import DiscreteDistributionHandmade as DiscreteDistributionHandmade
from sympy.core.symbol import Dummy as Dummy
from sympy.stats.crv_types import ExponentialDistribution as ExponentialDistribution
from sympy.stats.crv_types import GammaDistribution as GammaDistribution
from sympy.stats.drv_types import GeometricDistribution as GeometricDistribution
from sympy.stats.crv_types import LogNormalDistribution as LogNormalDistribution
from sympy.stats.drv_types import LogarithmicDistribution as LogarithmicDistribution
from sympy.stats.drv_types import NegativeBinomialDistribution as NegativeBinomialDistribution
from sympy.stats.crv_types import NormalDistribution as NormalDistribution
from sympy.stats.crv_types import ParetoDistribution as ParetoDistribution
from sympy.stats.drv_types import PoissonDistribution as PoissonDistribution
from sympy.stats.crv import SingleContinuousDistribution as SingleContinuousDistribution
from sympy.stats.frv import SingleFiniteDistribution as SingleFiniteDistribution
from sympy.stats.drv_types import SkellamDistribution as SkellamDistribution
from sympy.stats.crv_types import StudentTDistribution as StudentTDistribution
from sympy.stats.crv_types import UniformDistribution as UniformDistribution
from sympy.stats.drv_types import YuleSimonDistribution as YuleSimonDistribution
from sympy.stats.drv_types import ZetaDistribution as ZetaDistribution
from sympy.functions.elementary.exponential import exp as exp
from sympy.utilities.lambdify import lambdify as lambdify
from functools import singledispatch as singledispatch
from sympy.external import import_module
scipy = import_module('scipy', import_kwargs={'fromlist': ['stats']})
@singledispatch
def do_sample_scipy(dist, size, seed):
    return None
@do_sample_scipy.register(SingleContinuousDistribution)
def _(dist, size, seed):
    import scipy.stats
    z = Dummy('z')
    handmade_pdf = lambdify(z, dist.pdf(z), ['numpy', 'scipy'])

    class scipy_pdf(scipy.stats.rv_continuous):

        def _pdf(dist, x):
            return handmade_pdf(x)
    scipy_rv = scipy_pdf(a=float(dist.set._inf), b=float(dist.set._sup), name='scipy_pdf')
    return scipy_rv.rvs(size=size, random_state=seed)
@do_sample_scipy.register(ChiSquaredDistribution)
def _(dist, size, seed):
    return scipy.stats.chi2.rvs(df=float(dist.k), size=size, random_state=seed)
@do_sample_scipy.register(ExponentialDistribution)
def _(dist, size, seed):
    return scipy.stats.expon.rvs(scale=1 / float(dist.rate), size=size, random_state=seed)
@do_sample_scipy.register(GammaDistribution)
def _(dist, size, seed):
    return scipy.stats.gamma.rvs(a=float(dist.k), scale=float(dist.theta), size=size, random_state=seed)
@do_sample_scipy.register(LogNormalDistribution)
def _(dist, size, seed):
    return scipy.stats.lognorm.rvs(scale=float(exp(dist.mean)), s=float(dist.std), size=size, random_state=seed)
@do_sample_scipy.register(NormalDistribution)
def _(dist, size, seed):
    return scipy.stats.norm.rvs(loc=float(dist.mean), scale=float(dist.std), size=size, random_state=seed)
@do_sample_scipy.register(ParetoDistribution)
def _(dist, size, seed):
    return scipy.stats.pareto.rvs(b=float(dist.alpha), scale=float(dist.xm), size=size, random_state=seed)
@do_sample_scipy.register(StudentTDistribution)
def _(dist, size, seed):
    return scipy.stats.t.rvs(df=float(dist.nu), size=size, random_state=seed)
@do_sample_scipy.register(UniformDistribution)
def _(dist, size, seed):
    return scipy.stats.uniform.rvs(loc=float(dist.left), scale=float(dist.right - dist.left), size=size, random_state=seed)
@do_sample_scipy.register(BetaDistribution)
def _(dist, size, seed):
    return scipy.stats.beta.rvs(a=float(dist.alpha), b=float(dist.beta), size=size, random_state=seed)
@do_sample_scipy.register(CauchyDistribution)
def _(dist, size, seed):
    return scipy.stats.cauchy.rvs(loc=float(dist.x0), scale=float(dist.gamma), size=size, random_state=seed)
@do_sample_scipy.register(DiscreteDistributionHandmade)
def _(dist, size, seed):
    from scipy.stats import rv_discrete
    z = Dummy('z')
    handmade_pmf = lambdify(z, dist.pdf(z), ['numpy', 'scipy'])

    class scipy_pmf(rv_discrete):

        def _pmf(dist, x):
            return handmade_pmf(x)
    scipy_rv = scipy_pmf(a=float(dist.set._inf), b=float(dist.set._sup), name='scipy_pmf')
    return scipy_rv.rvs(size=size, random_state=seed)
@do_sample_scipy.register(GeometricDistribution)
def _(dist, size, seed):
    return scipy.stats.geom.rvs(p=float(dist.p), size=size, random_state=seed)
@do_sample_scipy.register(LogarithmicDistribution)
def _(dist, size, seed):
    return scipy.stats.logser.rvs(p=float(dist.p), size=size, random_state=seed)
@do_sample_scipy.register(NegativeBinomialDistribution)
def _(dist, size, seed):
    return scipy.stats.nbinom.rvs(n=float(dist.r), p=float(dist.p), size=size, random_state=seed)
@do_sample_scipy.register(PoissonDistribution)
def _(dist, size, seed):
    return scipy.stats.poisson.rvs(mu=float(dist.lamda), size=size, random_state=seed)
@do_sample_scipy.register(SkellamDistribution)
def _(dist, size, seed):
    return scipy.stats.skellam.rvs(mu1=float(dist.mu1), mu2=float(dist.mu2), size=size, random_state=seed)
@do_sample_scipy.register(YuleSimonDistribution)
def _(dist, size, seed):
    return scipy.stats.yulesimon.rvs(alpha=float(dist.rho), size=size, random_state=seed)
@do_sample_scipy.register(ZetaDistribution)
def _(dist, size, seed):
    return scipy.stats.zipf.rvs(a=float(dist.s), size=size, random_state=seed)
@do_sample_scipy.register(SingleFiniteDistribution)
def _(dist, size, seed):
    from scipy.stats import rv_discrete
    density_ = dist.dict
    x, y = ([], [])
    for k, v in density_.items():
        x.append(int(k))
        y.append(float(v))
    scipy_rv = rv_discrete(name='scipy_rv', values=(x, y))
    return scipy_rv.rvs(size=size, random_state=seed)
#: sympy.stats.stochastic_process
def StochasticPSpace__compute_expectation(self, expr, condition=None, evaluate=True, **kwargs):
    return self.process.expectation(expr, condition, evaluate, **kwargs)
#: sympy.stats.stochastic_process_types
from sympy.stats.rv import RandomIndexedSymbol as RandomIndexedSymbol
from sympy.core.relational import Relational as Relational
def MarkovProcess__replace_with_index(self, condition):
    if isinstance(condition, Relational):
        lhs, rhs = (condition.lhs, condition.rhs)
        if not isinstance(lhs, RandomIndexedSymbol):
            lhs, rhs = (rhs, lhs)
        condition = type(condition)(self.index_of.get(lhs, lhs), self.index_of.get(rhs, rhs))
    return condition
def StochasticProcess__sample(self):
    raise NotImplementedError('Abstract method for sampling queries.')
def StochasticStateSpaceOf__process(self):
    return self.args[0]
#: sympy.tensor.array.expressions.array_expressions
def ArrayContraction__free_indices(self):
    return self._free_indices[:]
#: sympy.tensor.tensor
from sympy.core.add import Add as Add
from sympy.core.mul import Mul as Mul
from sympy.tensor.tensor import TensAdd
from sympy.tensor.tensor import TensExpr
from sympy.tensor.tensor import TensMul
def get_postprocessor(cls):

    def _postprocessor(expr):
        tens_class = {Mul: TensMul, Add: TensAdd}[cls]
        if any((isinstance(a, TensExpr) for a in expr.args)):
            return tens_class(*expr.args)
        else:
            return expr
    return _postprocessor
def TensorIndexType__set_metric(self, tensor):
    self._metric = tensor
#: sympy.utilities.codegen
def CodeGenArgumentListError__missing_args(self):
    return self.args[1]
#: sympy.utilities.decorator
import inspect as inspect
from sympy.utilities.decorator import no_attrs_in_subclass
def doctest_depends_on(exe=None, modules=None, disable_viewers=None, python_version=None, ground_types=None):
    dependencies = {}
    if exe is not None:
        dependencies['executables'] = exe
    if modules is not None:
        dependencies['modules'] = modules
    if disable_viewers is not None:
        dependencies['disable_viewers'] = disable_viewers
    if python_version is not None:
        dependencies['python_version'] = python_version
    if ground_types is not None:
        dependencies['ground_types'] = ground_types

    def skiptests():
        from sympy.testing.runtests import DependencyError, SymPyDocTests, PyTestReporter
        r = PyTestReporter()
        t = SymPyDocTests(r, None)
        try:
            t._check_dependencies(**dependencies)
        except DependencyError:
            return True
        else:
            return False

    def depends_on_deco(fn):
        fn._doctest_depends_on = dependencies
        fn.__doctest_skip__ = skiptests
        if inspect.isclass(fn):
            fn._doctest_depdends_on = no_attrs_in_subclass(fn, fn._doctest_depends_on)
            fn.__doctest_skip__ = no_attrs_in_subclass(fn, fn.__doctest_skip__)
        return fn
    return depends_on_deco
#: sympy.utilities.iterables
from sympy.utilities.decorator import deprecated as deprecated
@deprecated('\n    Using interactive_traversal from the sympy.utilities.iterables submodule\n    is deprecated.\n\n    Instead, use interactive_traversal from the top-level sympy namespace,\n    like\n\n        sympy.interactive_traversal\n    ', deprecated_since_version='1.10', active_deprecations_target='deprecated-traversal-functions-moved')
def interactive_traversal(expr):
    from sympy.interactive.traversal import interactive_traversal as _interactive_traversal
    return _interactive_traversal(expr)
#: sympy.utilities.iterables#rest
from sympy.utilities.enumerative import MultisetPartitionTraverser as MultisetPartitionTraverser
from sympy.utilities.iterables import _set_partitions
from sympy.utilities.misc import as_int as as_int
from itertools import chain as chain
from itertools import combinations as combinations
from itertools import combinations_with_replacement as combinations_with_replacement
from sympy.utilities.iterables import flatten
from sympy.utilities.iterables import group
from sympy.utilities.iterables import has_variety
from sympy.utilities.enumerative import list_visitor as list_visitor
from sympy.utilities.iterables import multiset
from sympy.utilities.enumerative import multiset_partitions_taocp as multiset_partitions_taocp
from sympy.utilities.iterables import multiset_permutations
from sympy.utilities.iterables import ordered
from itertools import permutations as permutations
from itertools import product as product
from sympy.utilities.iterables import sequence_partitions
def reshape(seq, how):
    m = sum(flatten(how))
    n, rem = divmod(len(seq), m)
    if m < 0 or rem:
        raise ValueError('template must sum to positive number that divides the length of the sequence')
    i = 0
    container = type(how)
    rv = [None] * n
    for k in range(len(rv)):
        _rv = []
        for hi in how:
            if isinstance(hi, int):
                _rv.extend(seq[i:i + hi])
                i += hi
            else:
                n = sum(flatten(hi))
                hi_type = type(hi)
                _rv.append(hi_type(reshape(seq[i:i + n], hi)[0]))
                i += n
        rv[k] = container(_rv)
    return type(seq)(rv)
def variations(seq, n, repetition=False):
    if not repetition:
        seq = tuple(seq)
        if len(seq) < n:
            return iter(())
        return permutations(seq, n)
    elif n == 0:
        return iter(((),))
    else:
        return product(seq, repeat=n)
def subsets(seq, k=None, repetition=False):
    if k is None:
        if not repetition:
            return chain.from_iterable((combinations(seq, k) for k in range(len(seq) + 1)))
        else:
            return chain.from_iterable((combinations_with_replacement(seq, k) for k in range(len(seq) + 1)))
    elif not repetition:
        return combinations(seq, k)
    else:
        return combinations_with_replacement(seq, k)
def take(iter, n):
    return [value for _, value in zip(range(n), iter)]
def _partition(seq, vector, m=None):
    if m is None:
        m = max(vector) + 1
    elif isinstance(vector, int):
        vector, m = (m, vector)
    p = [[] for i in range(m)]
    for i, v in enumerate(vector):
        p[v].append(seq[i])
    return p
def multiset_partitions(multiset, m=None):
    if isinstance(multiset, int):
        n = multiset
        if m and m > n:
            return
        multiset = list(range(n))
        if m == 1:
            yield [multiset[:]]
            return
        for nc, q in _set_partitions(n):
            if m is None or nc == m:
                rv = [[] for i in range(nc)]
                for i in range(n):
                    rv[q[i]].append(multiset[i])
                yield rv
        return
    if len(multiset) == 1 and isinstance(multiset, str):
        multiset = [multiset]
    if not has_variety(multiset):
        n = len(multiset)
        if m and m > n:
            return
        if m == 1:
            yield [multiset[:]]
            return
        x = multiset[:1]
        for size, p in partitions(n, m, size=True):
            if m is None or size == m:
                rv = []
                for k in sorted(p):
                    rv.extend([x * k] * p[k])
                yield rv
    else:
        from sympy.core.sorting import ordered
        multiset = list(ordered(multiset))
        n = len(multiset)
        if m and m > n:
            return
        if m == 1:
            yield [multiset[:]]
            return
        elements, multiplicities = zip(*group(multiset, False))
        if len(elements) < len(multiset):
            if m:
                mpt = MultisetPartitionTraverser()
                for state in mpt.enum_range(multiplicities, m - 1, m):
                    yield list_visitor(state, elements)
            else:
                for state in multiset_partitions_taocp(multiplicities):
                    yield list_visitor(state, elements)
        else:
            for nc, q in _set_partitions(n):
                if m is None or nc == m:
                    rv = [[] for i in range(nc)]
                    for i in range(n):
                        rv[q[i]].append(i)
                    yield [[multiset[j] for j in i] for i in rv]
def partitions(n, m=None, k=None, size=False):
    if n <= 0 or (m is not None and m < 1) or (k is not None and k < 1) or (m and k and (m * k < n)):
        if size:
            yield (0, {})
        else:
            yield {}
        return
    if m is None:
        m = n
    else:
        m = min(m, n)
    k = min(k or n, n)
    n, m, k = (as_int(n), as_int(m), as_int(k))
    q, r = divmod(n, k)
    ms = {k: q}
    keys = [k]
    if r:
        ms[r] = 1
        keys.append(r)
    room = m - q - bool(r)
    if size:
        yield (sum(ms.values()), ms.copy())
    else:
        yield ms.copy()
    while keys != [1]:
        if keys[-1] == 1:
            del keys[-1]
            reuse = ms.pop(1)
            room += reuse
        else:
            reuse = 0
        while 1:
            i = keys[-1]
            newcount = ms[i] = ms[i] - 1
            reuse += i
            if newcount == 0:
                del keys[-1], ms[i]
            room += 1
            i -= 1
            q, r = divmod(reuse, i)
            need = q + bool(r)
            if need > room:
                if not keys:
                    return
                continue
            ms[i] = q
            keys.append(i)
            if r:
                ms[r] = 1
                keys.append(r)
            break
        room -= need
        if size:
            yield (sum(ms.values()), ms.copy())
        else:
            yield ms.copy()
def binary_partitions(n):
    from math import ceil, log2
    power = int(2 ** ceil(log2(n)))
    acc = 0
    partition = []
    while power:
        if acc + power <= n:
            partition.append(power)
            acc += power
        power >>= 1
    last_num = len(partition) - 1 - (n & 1)
    while last_num >= 0:
        yield partition
        if partition[last_num] == 2:
            partition[last_num] = 1
            partition.append(1)
            last_num -= 1
            continue
        partition.append(1)
        partition[last_num] >>= 1
        x = partition[last_num + 1] = partition[last_num]
        last_num += 1
        while x > 1:
            if x <= len(partition) - last_num - 1:
                del partition[-x + 1:]
                last_num += 1
                partition[last_num] = x
            else:
                x >>= 1
    yield ([1] * n)
def generate_oriented_forest(n):
    P = list(range(-1, n))
    while True:
        yield P[1:]
        if P[n] > 0:
            P[n] = P[P[n]]
        else:
            for p in range(n - 1, 0, -1):
                if P[p] != 0:
                    target = P[p] - 1
                    for q in range(p - 1, 0, -1):
                        if P[q] == target:
                            break
                    offset = p - q
                    for i in range(p, n + 1):
                        P[i] = P[i - offset]
                    break
            else:
                break
def kbins(l, k, ordered=None):
    if ordered is None:
        yield from sequence_partitions(l, k)
    elif ordered == 11:
        for pl in multiset_permutations(l):
            pl = list(pl)
            yield from sequence_partitions(pl, k)
    elif ordered == 0:
        yield from multiset_partitions(l, k)
    elif ordered == 10:
        for p in multiset_partitions(l, k):
            for perm in permutations(p):
                yield list(perm)
    elif ordered == 1:
        for kgot, p in partitions(len(l), k, size=True):
            if kgot != k:
                continue
            for li in multiset_permutations(l):
                rv = []
                i = j = 0
                li = list(li)
                for size, multiplicity in sorted(p.items()):
                    for m in range(multiplicity):
                        j = i + size
                        rv.append(li[i:j])
                        i = j
                yield rv
    else:
        raise ValueError('ordered must be one of 00, 01, 10 or 11, not %s' % ordered)
#: sympy.utilities.magic
def pollute(names, objects):
    from inspect import currentframe
    frame = currentframe().f_back.f_back
    try:
        for name, obj in zip(names, objects):
            frame.f_globals[name] = obj
    finally:
        del frame
#: sympy.utilities.matchpy_connector
from collections import namedtuple
class Wildcard:

    def __init__(self, min_length, fixed_size, variable_name, optional):
        self.min_count = min_length
        self.fixed_size = fixed_size
        self.variable_name = variable_name
        self.optional = optional
ReplacementInfo = namedtuple('ReplacementInfo', 'replacement info')
#: sympy.utilities.misc#rest
from sympy.utilities.misc import _replace
def replace(string, *reps):
    if len(reps) == 1:
        kv = reps[0]
        if isinstance(kv, dict):
            reps = kv
        else:
            return string.replace(*kv)
    else:
        reps = dict(reps)
    return _replace(reps)(string)
def translate(s, a, b=None, c=None):
    mr = {}
    if a is None:
        if c is not None:
            raise ValueError('c should be None when a=None is passed, instead got %s' % c)
        if b is None:
            return s
        c = b
        a = b = ''
    elif isinstance(a, dict):
        short = {}
        for k in list(a.keys()):
            if len(k) == 1 and len(a[k]) == 1:
                short[k] = a.pop(k)
        mr = a
        c = b
        if short:
            a, b = [''.join(i) for i in list(zip(*short.items()))]
        else:
            a = b = ''
    elif len(a) != len(b):
        raise ValueError('oldchars and newchars have different lengths')
    if c:
        val = str.maketrans('', '', c)
        s = s.translate(val)
    s = replace(s, mr)
    n = str.maketrans(a, b)
    return s.translate(n)
#: sympy.vector.orienters
def ThreeAngleOrienter__rot_order(self):
    return self._rot_order
#: sympy.vector.vector
from sympy.core.add import Add as Add
from sympy.vector.vector import VectorAdd
from sympy.vector.kind import VectorKind as VectorKind
def get_postprocessor(cls):

    def _postprocessor(expr):
        vec_class = {Add: VectorAdd}[cls]
        vectors = []
        for term in expr.args:
            if isinstance(term.kind, VectorKind):
                vectors.append(term)
        if vec_class == VectorAdd:
            return VectorAdd(*vectors).doit(deep=False)
    return _postprocessor
