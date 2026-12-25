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
from sympy.assumptions.assume import AppliedPredicate as AppliedPredicate
from sympy.matrices.kind import MatrixKind as MatrixKind
from sympy.assumptions.lra_satask import NumberKind
from sympy.assumptions.lra_satask import Q
from sympy.assumptions.lra_satask import S
from sympy.logic.algorithms.lra_theory import UnhandledInput as UnhandledInput
from sympy.assumptions.lra_satask import WHITE_LIST
from sympy.assumptions.lra_satask import _preprocess
from sympy.assumptions.lra_satask import extract_pred_from_old_assum
from sympy.logic.inference import satisfiable as satisfiable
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
#: sympy.combinatorics.fp_groups
from sympy.combinatorics.fp_groups import FpGroup
from sympy.utilities.decorator import public as public
@public
def xfp_group(fr_grp, relators=()):
    _fp_group = FpGroup(fr_grp, relators)
    return (_fp_group, _fp_group._generators)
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
from sympy.core.assumptions import _assume_rules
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
class InconsistentAssumptions(ValueError):

    def __str__(self):
        kb, fact, value = self.args
        return '%s, %s=%s' % (kb, fact, value)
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
#: sympy.crypto.crypto
import warnings as warnings
class NonInvertibleCipherWarning(RuntimeWarning):

    def __init__(self, msg):
        self.fullMessage = msg

    def __str__(self):
        return '\n\t' + self.fullMessage

    def warn(self, stacklevel=3):
        warnings.warn(self, stacklevel=stacklevel)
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
#: sympy.integrals.laplace
from sympy.integrals.laplace import _LT_level
import sympy as sympy
import sys as sys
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
#: sympy.logic.algorithms.lra_theory
from sympy.logic.algorithms.lra_theory import ALLOWED_PRED
from sympy.assumptions.assume import AppliedPredicate as AppliedPredicate
from sympy.core.symbol import Dummy as Dummy
from sympy.core.relational import Equality as Eq
from sympy.logic.algorithms.lra_theory import HANDLE_NEGATION
from sympy.matrices.dense import MutableDenseMatrix as Matrix
from sympy.assumptions.assume import Predicate as Predicate
from sympy.logic.algorithms.lra_theory import Q
from sympy.core.numbers import Rational as Rational
from sympy.logic.algorithms.lra_theory import S
from sympy.logic.algorithms.lra_theory import UnhandledInput
from sympy.logic.algorithms.lra_theory import _eval_binrel
from sympy.logic.algorithms.lra_theory import _list_terms
from sympy.logic.algorithms.lra_theory import _sep_const_coeff
from sympy.logic.algorithms.lra_theory import _sep_const_terms
from sympy.matrices.dense import eye as eye
from sympy.solvers.solveset import linear_eq_to_matrix as linear_eq_to_matrix
from sympy.logic.algorithms.lra_theory import oo
class LRASolver:

    def __init__(self, A, slack_variables, nonslack_variables, enc_to_boundary, s_subs, testing_mode):
        self.run_checks = testing_mode
        self.s_subs = s_subs
        if any((not isinstance(a, Rational) for a in A)):
            raise UnhandledInput('Non-rational numbers are not handled')
        if any((not isinstance(b.bound, Rational) for b in enc_to_boundary.values())):
            raise UnhandledInput('Non-rational numbers are not handled')
        m, n = (len(slack_variables), len(slack_variables) + len(nonslack_variables))
        if m != 0:
            assert A.shape == (m, n)
        if self.run_checks:
            assert A[:, n - m:] == -eye(m)
        self.enc_to_boundary = enc_to_boundary
        self.boundary_to_enc = {value: key for key, value in enc_to_boundary.items()}
        self.A = A
        self.slack = slack_variables
        self.nonslack = nonslack_variables
        self.all_var = nonslack_variables + slack_variables
        self.slack_set = set(slack_variables)
        self.is_sat = True
        self.result = None

    @staticmethod
    def from_encoded_cnf(encoded_cnf, testing_mode=False):
        encoding = {}
        A = []
        basic = []
        s_count = 0
        s_subs = {}
        nonbasic = []
        if testing_mode:
            encoded_cnf_items = sorted(encoded_cnf.encoding.items(), key=lambda x: str(x))
        else:
            encoded_cnf_items = encoded_cnf.encoding.items()
        empty_var = Dummy()
        var_to_lra_var = {}
        conflicts = []
        for prop, enc in encoded_cnf_items:
            if isinstance(prop, Predicate):
                prop = prop(empty_var)
            if not isinstance(prop, AppliedPredicate):
                if prop == True:
                    conflicts.append([enc])
                    continue
                if prop == False:
                    conflicts.append([-enc])
                    continue
                raise ValueError(f'Unhandled Predicate: {prop}')
            assert prop.function in ALLOWED_PRED
            if prop.lhs == S.NaN or prop.rhs == S.NaN:
                raise ValueError(f'{prop} contains nan')
            if prop.lhs.is_imaginary or prop.rhs.is_imaginary:
                raise UnhandledInput(f'{prop} contains an imaginary component')
            if prop.lhs == oo or prop.rhs == oo:
                raise UnhandledInput(f'{prop} contains infinity')
            prop = _eval_binrel(prop)
            if prop == True:
                conflicts.append([enc])
                continue
            elif prop == False:
                conflicts.append([-enc])
                continue
            elif prop is None:
                raise UnhandledInput(f'{prop} could not be simplified')
            expr = prop.lhs - prop.rhs
            if prop.function in [Q.ge, Q.gt]:
                expr = -expr
            if prop.function in [Q.le, Q.ge]:
                bool = expr <= 0
            elif prop.function in [Q.lt, Q.gt]:
                bool = expr < 0
            else:
                assert prop.function == Q.eq
                bool = Eq(expr, 0)
            if bool == True:
                conflicts.append([enc])
                continue
            elif bool == False:
                conflicts.append([-enc])
                continue
            vars, const = _sep_const_terms(expr)
            vars, var_coeff = _sep_const_coeff(vars)
            const = const / var_coeff
            terms = _list_terms(vars)
            for term in terms:
                term, _ = _sep_const_coeff(term)
                assert len(term.free_symbols) > 0
                if term not in var_to_lra_var:
                    var_to_lra_var[term] = LRAVariable(term)
                    nonbasic.append(term)
            if len(terms) > 1:
                if vars not in s_subs:
                    s_count += 1
                    d = Dummy(f's{s_count}')
                    var_to_lra_var[d] = LRAVariable(d)
                    basic.append(d)
                    s_subs[vars] = d
                    A.append(vars - d)
                var = s_subs[vars]
            else:
                var = terms[0]
            assert var_coeff != 0
            equality = prop.function == Q.eq
            upper = var_coeff > 0 if not equality else None
            strict = prop.function in [Q.gt, Q.lt]
            b = Boundary(var_to_lra_var[var], -const, upper, equality, strict)
            encoding[enc] = b
        fs = [v.free_symbols for v in nonbasic + basic]
        assert all((len(syms) > 0 for syms in fs))
        fs_count = sum((len(syms) for syms in fs))
        if len(fs) > 0 and len(set.union(*fs)) < fs_count:
            raise UnhandledInput('Nonlinearity is not handled')
        A, _ = linear_eq_to_matrix(A, nonbasic + basic)
        nonbasic = [var_to_lra_var[nb] for nb in nonbasic]
        basic = [var_to_lra_var[b] for b in basic]
        for idx, var in enumerate(nonbasic + basic):
            var.col_idx = idx
        return (LRASolver(A, basic, nonbasic, encoding, s_subs, testing_mode), conflicts)

    def reset_bounds(self):
        self.result = None
        for var in self.all_var:
            var.lower = LRARational(-float('inf'), 0)
            var.lower_from_eq = False
            var.lower_from_neg = False
            var.upper = LRARational(float('inf'), 0)
            var.upper_from_eq = False
            var.lower_from_neg = False
            var.assign = LRARational(0, 0)

    def assert_lit(self, enc_constraint):
        if abs(enc_constraint) not in self.enc_to_boundary:
            return None
        if not HANDLE_NEGATION and enc_constraint < 0:
            return None
        boundary = self.enc_to_boundary[abs(enc_constraint)]
        sym, c, negated = (boundary.var, boundary.bound, enc_constraint < 0)
        if boundary.equality and negated:
            return None
        upper = boundary.upper != negated
        if boundary.strict != negated:
            delta = -1 if upper else 1
            c = LRARational(c, delta)
        else:
            c = LRARational(c, 0)
        if boundary.equality:
            res1 = self._assert_lower(sym, c, from_equality=True, from_neg=negated)
            if res1 and res1[0] == False:
                res = res1
            else:
                res2 = self._assert_upper(sym, c, from_equality=True, from_neg=negated)
                res = res2
        elif upper:
            res = self._assert_upper(sym, c, from_neg=negated)
        else:
            res = self._assert_lower(sym, c, from_neg=negated)
        if self.is_sat and sym not in self.slack_set:
            self.is_sat = res is None
        else:
            self.is_sat = False
        return res

    def _assert_upper(self, xi, ci, from_equality=False, from_neg=False):
        if self.result:
            assert self.result[0] != False
        self.result = None
        if ci >= xi.upper:
            return None
        if ci < xi.lower:
            assert (xi.lower[1] >= 0) is True
            assert (ci[1] <= 0) is True
            lit1, neg1 = Boundary.from_lower(xi)
            lit2 = Boundary(var=xi, const=ci[0], strict=ci[1] != 0, upper=True, equality=from_equality)
            if from_neg:
                lit2 = lit2.get_negated()
            neg2 = -1 if from_neg else 1
            conflict = [-neg1 * self.boundary_to_enc[lit1], -neg2 * self.boundary_to_enc[lit2]]
            self.result = (False, conflict)
            return self.result
        xi.upper = ci
        xi.upper_from_eq = from_equality
        xi.upper_from_neg = from_neg
        if xi in self.nonslack and xi.assign > ci:
            self._update(xi, ci)
        if self.run_checks and all((v.assign[0] != float('inf') and v.assign[0] != -float('inf') for v in self.all_var)):
            M = self.A
            X = Matrix([v.assign[0] for v in self.all_var])
            assert all((abs(val) < 10 ** (-10) for val in M * X))
        return None

    def _assert_lower(self, xi, ci, from_equality=False, from_neg=False):
        if self.result:
            assert self.result[0] != False
        self.result = None
        if ci <= xi.lower:
            return None
        if ci > xi.upper:
            assert (xi.upper[1] <= 0) is True
            assert (ci[1] >= 0) is True
            lit1, neg1 = Boundary.from_upper(xi)
            lit2 = Boundary(var=xi, const=ci[0], strict=ci[1] != 0, upper=False, equality=from_equality)
            if from_neg:
                lit2 = lit2.get_negated()
            neg2 = -1 if from_neg else 1
            conflict = [-neg1 * self.boundary_to_enc[lit1], -neg2 * self.boundary_to_enc[lit2]]
            self.result = (False, conflict)
            return self.result
        xi.lower = ci
        xi.lower_from_eq = from_equality
        xi.lower_from_neg = from_neg
        if xi in self.nonslack and xi.assign < ci:
            self._update(xi, ci)
        if self.run_checks and all((v.assign[0] != float('inf') and v.assign[0] != -float('inf') for v in self.all_var)):
            M = self.A
            X = Matrix([v.assign[0] for v in self.all_var])
            assert all((abs(val) < 10 ** (-10) for val in M * X))
        return None

    def _update(self, xi, v):
        i = xi.col_idx
        for j, b in enumerate(self.slack):
            aji = self.A[j, i]
            b.assign = b.assign + (v - xi.assign) * aji
        xi.assign = v

    def check(self):
        if self.is_sat:
            return (True, {var: var.assign for var in self.all_var})
        if self.result:
            return self.result
        from sympy.matrices.dense import Matrix
        M = self.A.copy()
        basic = {s: i for i, s in enumerate(self.slack)}
        nonbasic = set(self.nonslack)
        while True:
            if self.run_checks:
                assert all(((nb.assign >= nb.lower) == True and (nb.assign <= nb.upper) == True for nb in nonbasic))
                if all((v.assign[0] != float('inf') and v.assign[0] != -float('inf') for v in self.all_var)):
                    X = Matrix([v.assign[0] for v in self.all_var])
                    assert all((abs(val) < 10 ** (-10) for val in M * X))
                assert all((x.upper[1] <= 0 for x in self.all_var))
                assert all((x.lower[1] >= 0 for x in self.all_var))
            cand = [b for b in basic if b.assign < b.lower or b.assign > b.upper]
            if len(cand) == 0:
                return (True, {var: var.assign for var in self.all_var})
            xi = min(cand, key=lambda v: v.col_idx)
            i = basic[xi]
            if xi.assign < xi.lower:
                cand = [nb for nb in nonbasic if M[i, nb.col_idx] > 0 and nb.assign < nb.upper or (M[i, nb.col_idx] < 0 and nb.assign > nb.lower)]
                if len(cand) == 0:
                    N_plus = [nb for nb in nonbasic if M[i, nb.col_idx] > 0]
                    N_minus = [nb for nb in nonbasic if M[i, nb.col_idx] < 0]
                    conflict = []
                    conflict += [Boundary.from_upper(nb) for nb in N_plus]
                    conflict += [Boundary.from_lower(nb) for nb in N_minus]
                    conflict.append(Boundary.from_lower(xi))
                    conflict = [-neg * self.boundary_to_enc[c] for c, neg in conflict]
                    return (False, conflict)
                xj = min(cand, key=str)
                M = self._pivot_and_update(M, basic, nonbasic, xi, xj, xi.lower)
            if xi.assign > xi.upper:
                cand = [nb for nb in nonbasic if M[i, nb.col_idx] < 0 and nb.assign < nb.upper or (M[i, nb.col_idx] > 0 and nb.assign > nb.lower)]
                if len(cand) == 0:
                    N_plus = [nb for nb in nonbasic if M[i, nb.col_idx] > 0]
                    N_minus = [nb for nb in nonbasic if M[i, nb.col_idx] < 0]
                    conflict = []
                    conflict += [Boundary.from_upper(nb) for nb in N_minus]
                    conflict += [Boundary.from_lower(nb) for nb in N_plus]
                    conflict.append(Boundary.from_upper(xi))
                    conflict = [-neg * self.boundary_to_enc[c] for c, neg in conflict]
                    return (False, conflict)
                xj = min(cand, key=lambda v: v.col_idx)
                M = self._pivot_and_update(M, basic, nonbasic, xi, xj, xi.upper)

    def _pivot_and_update(self, M, basic, nonbasic, xi, xj, v):
        i, j = (basic[xi], xj.col_idx)
        assert M[i, j] != 0
        theta = (v - xi.assign) * (1 / M[i, j])
        xi.assign = v
        xj.assign = xj.assign + theta
        for xk in basic:
            if xk != xi:
                k = basic[xk]
                akj = M[k, j]
                xk.assign = xk.assign + theta * akj
        basic[xj] = basic[xi]
        del basic[xi]
        nonbasic.add(xi)
        nonbasic.remove(xj)
        return self._pivot(M, i, j)

    @staticmethod
    def _pivot(M, i, j):
        _, _, Mij = (M[i, :], M[:, j], M[i, j])
        if Mij == 0:
            raise ZeroDivisionError('Tried to pivot about zero-valued entry.')
        A = M.copy()
        A[i, :] = -A[i, :] / Mij
        for row in range(M.shape[0]):
            if row != i:
                A[row, :] = A[row, :] + A[row, j] * A[i, :]
        return A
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
class LRARational:

    def __init__(self, rational, delta):
        self.value = (rational, delta)

    def __lt__(self, other):
        return self.value < other.value

    def __le__(self, other):
        return self.value <= other.value

    def __eq__(self, other):
        return self.value == other.value

    def __add__(self, other):
        return LRARational(self.value[0] + other.value[0], self.value[1] + other.value[1])

    def __sub__(self, other):
        return LRARational(self.value[0] - other.value[0], self.value[1] - other.value[1])

    def __mul__(self, other):
        assert not isinstance(other, LRARational)
        return LRARational(self.value[0] * other, self.value[1] * other)

    def __getitem__(self, index):
        return self.value[index]

    def __repr__(self):
        return repr(self.value)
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
#: sympy.matrices.expressions.slice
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
#: sympy.parsing.sympy_parser
from sympy.parsing.sympy_parser import TOKEN
class ParenthesisGroup(list[TOKEN]):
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
#: sympy.polys.densebasic
from sympy.polys.densebasic import dmp_slice_in
def dmp_slice(f, m, n, u, K):
    return dmp_slice_in(f, m, n, 0, u, K)
#: sympy.polys.groebnertools
def sig_key(s, order):
    return (-s[1], order(s[0]))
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
def monomial_pow(A, n):
    return tuple([a * n for a in A])
#: sympy.polys.numberfields.galois_resolvents
from mpmath.ctx_mp import MPContext as MPContext
from sympy.polys.polytools import Poly as Poly
from sympy.polys.numberfields.galois_resolvents import ResolventException
from sympy.polys.numberfields.galois_resolvents import ZZ
from sympy.core.evalf import _evalf_with_bounded_error as _evalf_with_bounded_error
from sympy.polys.densetools import dup_eval as dup_eval
from sympy.core.evalf import evalf as evalf
from sympy.core.evalf import fastlog as fastlog
from sympy.utilities.lambdify import lambdify as lambdify
from mpmath.libmp.libmpf import prec_to_dps as prec_to_dps
from sympy.polys.polyroots import preprocess_roots as preprocess_roots
from sympy.core.evalf import quad_to_mpmath as quad_to_mpmath
from sympy.core.symbol import symbols as symbols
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
#: sympy.polys.subresultants_qq_zz
from sympy.polys.subresultants_qq_zz import rotate_r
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
#: sympy.series.gruntz
from sympy.series.gruntz import reduce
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
#: sympy.utilities.matchpy_connector
from typing import NamedTuple as NamedTuple
class ReplacementInfo(NamedTuple):
