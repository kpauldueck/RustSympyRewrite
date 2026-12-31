# A small `hypothesis` of our own: what `given` and `strategies` are asked for
# in SymPy's tests. It tries the same examples each time, first the smallest
# and the edges, then others at random, and does not shrink the one that
# fails. (Nothing here comes from the source of Hypothesis, which is under the
# MPL; the names and what they mean are from its documentation.)
from fractions import Fraction
from random import Random

EXAMPLES = 100


class UnsatisfiedAssumption(Exception):
    pass


class Unsatisfiable(Exception):
    pass


class SearchStrategy:
    # `draw(random, n)` gives the value for example number `n`.
    def __init__(self, draw):
        self.draw = draw

    def map(self, pack):
        return SearchStrategy(lambda random, n: pack(self.draw(random, n)))

    def filter(self, condition):
        def draw(random, n):
            for i in range(100):
                value = self.draw(random, n + i)
                if condition(value):
                    return value
            raise UnsatisfiedAssumption
        return SearchStrategy(draw)

    def flatmap(self, expand):
        return SearchStrategy(lambda random, n: expand(self.draw(random, n)).draw(random, n))

    def __or__(self, other):
        return one_of(self, other)


def just(value):
    return SearchStrategy(lambda random, n: value)


def none():
    return just(None)


def sampled_from(elements):
    elements = list(elements)
    return SearchStrategy(lambda random, n: elements[n] if n < len(elements) else random.choice(elements))


def booleans():
    return sampled_from([False, True])


def integers(min_value=None, max_value=None):
    if min_value is not None and max_value is not None and min_value > max_value:
        raise ValueError('min_value is larger than max_value')

    def inside(i):
        return (min_value is None or i >= min_value) and (max_value is None or i <= max_value)
    edges = [i for i in (0, 1, -1, 2, min_value, max_value) if i is not None and inside(i)]

    def draw(random, n):
        # (an edge now and then later on too, for values that meet others)
        if n < len(edges):
            return edges[n]
        if random.randint(0, 9) == 0:
            return random.choice(edges)
        # numbers of every size: the small ones are the most telling
        size = 1 << random.choice([2, 4, 8, 16, 32, 64])
        if min_value is None and max_value is None:
            return random.randint(-size, size)
        if min_value is None:
            return max_value - random.randint(0, size)
        if max_value is None:
            return min_value + random.randint(0, size)
        return min_value + random.randint(0, min(size, max_value - min_value))
    return SearchStrategy(draw)


def fractions(min_value=None, max_value=None, *, max_denominator=None):
    if max_denominator is None:
        max_denominator = 1 << 32
    whole = integers()

    def draw(random, n):
        below = integers(1, max_denominator).draw(random, n)
        if min_value is None and max_value is None:
            return Fraction(whole.draw(random, n), below)
        if min_value is None:
            return Fraction(max_value) - Fraction(abs(whole.draw(random, n)), below)
        if max_value is None:
            return Fraction(min_value) + Fraction(abs(whole.draw(random, n)), below)
        low, high = Fraction(min_value), Fraction(max_value)
        part = Fraction(random.randint(0, below), below)
        value = low + (high - low)*part
        return value if value.denominator <= max_denominator else low
    return SearchStrategy(draw)


def lists(elements, *, min_size=0, max_size=None):
    top = min_size + 10 if max_size is None else max_size

    def draw(random, n):
        size = min_size + n if n < 2 else random.randint(min_size, top)
        return [elements.draw(random, n + i) for i in range(min(size, top))]
    return SearchStrategy(draw)


def tuples(*args):
    return SearchStrategy(lambda random, n: tuple([a.draw(random, n) for a in args]))


def one_of(*args):
    args = list(args[0]) if len(args) == 1 and isinstance(args[0], (list, tuple)) else list(args)
    return SearchStrategy(lambda random, n: args[n % len(args)].draw(random, n // len(args)))


def builds(target, *args, **kwargs):
    def draw(random, n):
        values = [a.draw(random, n) for a in args]
        return target(*values, **{k: v.draw(random, n) for k, v in kwargs.items()})
    return SearchStrategy(draw)


def assume(condition):
    if not condition:
        raise UnsatisfiedAssumption
    return True


def given(*strategies, **named):
    if not strategies and not named:
        raise TypeError('given must be called with at least one argument')

    def decorate(test):
        def run(*args, **kwargs):
            random = Random(0)
            done = 0
            # (the edges of one argument meet different ones of the next)
            for n in range(10*EXAMPLES):
                if done == EXAMPLES:
                    break
                try:
                    values = [s.draw(random, n) for s in strategies]
                    pairs = {k: s.draw(random, n // (i + 1)) for i, (k, s) in enumerate(named.items())}
                    test(*args, *values, **kwargs, **pairs)
                except UnsatisfiedAssumption:
                    continue
                done += 1
            if not done:
                raise Unsatisfiable('no example satisfies the assumptions of ' + test.__name__)
        run.__name__ = test.__name__
        return run
    return decorate
