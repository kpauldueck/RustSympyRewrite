import sympy.utilities.iterables as it
from sympy import *
from sympy.abc import x
r = range(5)
print(x in r, 2.0 in r, 'a' in r, Integer(2) in r, Rational(1, 2) in r, True in r, -1 in range(5, -5, -2), 0 in range(5, -5, -2))
print(r == range(0, 5), r == [0, 1, 2, 3, 4], range(0) == range(5, 5), range(0, 3, 2) == range(0, 4, 2), Range(5) == r)
print(r.start, r.stop, r.step, r.index(2), r.count(7), range(1, 20, 4)[::-2], r[5:2], r[5:], r[-3:])
print([1, 2, 1].index(1, 1), (1, 2, 1).index(1, -1, 3), {r: 1}[range(5)])
print(len(list(it.subsets(range(6)))), it.flatten([r, [1, {2}]]), cse(range(3)))
print(list(it.kbins(range(3), 2)), list(it.kbins(range(3), 2, ordered=1)))
print(it.common_prefix(range(3), range(4)), it.common_suffix(range(3), range(1, 3)), list(it.prefixes(range(2))), list(it.postfixes(range(0, 6, 2))))
print(list(it.sequence_partitions_empty(range(2), 2)))
print(default_sort_key(range(2)) < default_sort_key([5, 6]), pi.n(-1))
for f in (lambda: it.rotate_left(r, 1), lambda: it.rotate_right(r, 1), lambda: it.minlex(r), lambda: it.least_rotation(r), lambda: it.reshape(range(4), [2])):
    try:
        print(f())
    except TypeError:
        print('TypeError')
