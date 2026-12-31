//! Python code run statement by statement, as `./ci.sh direct` does it: what
//! the replayed calls of SymPy's tests cannot show.

use std::time::{Duration, Instant};

use rsympy::core::parsing::pyrun::Session;
use rsympy::run_within;

/// What the statements print; each is one that must not fail.
fn printed(code: &[&str]) -> String {
    rsympy::raw::install();
    let mut session = Session::default();
    let mut out = String::new();
    for statement in code {
        match session.run(statement) {
            Ok((_, text)) => out.push_str(&text),
            Err(e) => panic!("{statement}\n{e:?}"),
        }
    }
    out
}

#[test]
fn generators_pause_at_each_yield() {
    let text = printed(&[
        "def g(seen):\n    for i in range(3):\n        got = yield i\n        seen.append(got)\n    \
         print('end')",
        "seen = []",
        "it = g(seen)",
        "print(next(it), seen)",
        "print(it.send('a'), seen)",
        "print(list(it), seen)",
    ]);
    assert_eq!(text, "0 []\n1 ['a']\nend\n[2] ['a', None, None]\n");
}

#[test]
fn context_managers_see_what_the_block_did() {
    let text = printed(&[
        "import contextlib",
        "@contextlib.contextmanager\ndef collect():\n    found = []\n    try:\n        \
         yield found.append\n    except ValueError:\n        found.append('caught')\n    \
         finally:\n        print(found)",
        "with collect() as add:\n    add(1)",
        "with collect() as add:\n    add(2)\n    raise ValueError",
    ]);
    assert_eq!(text, "[1]\n[2, 'caught']\n");
}

#[test]
fn enum_members_and_decorated_functions_keep_their_names() {
    let text = printed(&[
        "from enum import Enum",
        "from sympy.core.cache import cacheit",
        "class Color(Enum):\n    RED = 1\n    BLUE = 2",
        "print(Color.RED, Color.BLUE.value, Color.RED == Color.BLUE, [Color.RED])",
        "@cacheit\ndef f(x):\n    'What f does.'\n    return x",
        "print(f.__name__, f.__doc__, f([1]))",
    ]);
    assert_eq!(
        text,
        "Color.RED 2 False [<Color.RED: 1>]\nf What f does. [1]\n"
    );
}

#[test]
fn the_order_of_a_set_can_be_left_open() {
    let code = "S = {Symbol('a'), Symbol('b')}\nprint(S.pop() in (Symbol('a'), Symbol('b')))";
    rsympy::raw::install();
    let run = || {
        let mut session = Session::default();
        session.import_all();
        session.run(code)
    };
    assert!(run().is_err());
    rsympy::core::ctx::allow_any_set_order();
    assert_eq!(run().expect("it runs").1, "True\n");
}

/// Equal roots can show different generators: the order of the solutions must
/// not depend on which of them was sorted first.
#[test]
fn roots_of_a_system_are_listed_as_sympy_does() {
    let text = printed(&[
        "from sympy import *",
        "x, y = symbols('x y')",
        "s = nonlinsolve([2*x*y**2 + 2*x - 3*x**2 + 4, -3*x*y + 2*x**2 - 3*y - 30], [x, y])",
        "print([list(t[0].atoms(CRootOf))[0].args[1] for t in s])",
        "s = nonlinsolve([4*x**2*y + 2*x*y**2 - x**3 + 64, y**2 - y - x + 3], [x, y])",
        "print([t[1].args[1] for t in s])",
    ]);
    assert_eq!(text, "[3, 4, 0, 1, 2]\n[2, 3, 4, 5, 0, 1]\n");
}

/// `vring` puts its letters into the names of its caller; a text has none.
#[test]
fn letters_of_a_ring_do_not_outlive_a_reset() {
    rsympy::raw::install();
    rsympy::raw::sympify_str_with("vring('x,y', ZZ, lex)", Default::default());
    rsympy::core::ctx::reset();
    let text = printed(&[
        "from sympy import Symbol",
        "x = Symbol('x')",
        "print(type(x))",
    ]);
    assert_eq!(text, "<class 'sympy.core.symbol.Symbol'>\n");
}

#[test]
fn names_made_outside_do_not_reach_a_session() {
    rsympy::raw::install();
    // (`vring` binds x where it's called, which is no session)
    rsympy::raw::sympify_str_with("vring('x', ZZ, lex)", Default::default());
    let text = printed(&[
        "from sympy import Symbol",
        "x = Symbol('x')",
        "print(type(x).__name__)",
        "from sympy import var",
        "y = var('z')",
        "print(z)",
    ]);
    assert_eq!(text, "Symbol\nz\n");
}

/// Nothing long is cut off without a word.
#[test]
fn long_ranges_and_iterators_are_whole() {
    let text = printed(&[
        "from sympy import *",
        "from sympy.ntheory.residue_ntheory import sqrt_mod_iter",
        "print(sum(range(3000000)), len(list(range(600000))), max(range(700000)))",
        "print(len(range(10**12)), next(iter(range(5, 10**12))))",
        "print(len(range(7, 0, -2)), len(range(0, 7, 3)), len(range(3, 3)), range(10**12)[-1])",
        "print(sum(i for i in range(600000)))",
        "print(len(list(sqrt_mod_iter(0, 10**10))))",
        "print(len(list(Range(3000).__iter__())), len(list(PowerSet(FiniteSet(*range(11))).__iter__())))",
        "it = S.Naturals.__iter__()",
        "print([next(it) for i in range(1100)][-1])",
    ]);
    assert_eq!(
        text,
        "4499998500000 600000 699999\n1000000000000 5\n4 3 0 999999999999\n179999700000\n100000\n3000 2048\n1100\n"
    );
}

/// Python code without any expression of SymPy ends in time too.
#[test]
fn endless_code_sees_the_time_limit() {
    rsympy::raw::install();
    for code in [
        "while True: pass",
        "for i in count(): pass",
        "list(zip(count(), count()))",
        "while f(1): x = 1",
        "[0 for i in range(10**12) if i < 0]",
        "sum(i for i in range(10**12))",
        "any(g())",
        "h(40)",
    ] {
        let start = Instant::now();
        let got: Result<(), _> = run_within(Duration::from_millis(200), move || {
            let mut session = Session::default();
            // (an error, not the end of the program)
            session
                .run("def e(n): return e(n + 1)")
                .expect("a definition");
            assert!(session.run("e(0)").is_err());
            for made in [
                "from itertools import count",
                "def f(x):\n    return x",
                "def g():\n    while True:\n        yield 0",
                "def h(n):\n    return n if n < 2 else h(n - 1) + h(n - 2)",
            ] {
                session.run(made).expect("a definition");
            }
            match session.run(code) {
                Ok(_) => panic!("it has no end"),
                Err(e) => Err(e.into()),
            }
        });
        // (a fast computer lists as many items as are allowed before that)
        let listed = code.starts_with("list(")
            && matches!(&got, Err(rsympy::Error::NotPorted(why)) if why.contains("long generator"));
        assert!(
            listed || matches!(got, Err(rsympy::Error::TimeLimit)),
            "{code}: {got:?}"
        );
        // (after 50 ms more the caller would give up on the thread)
        println!("{code}: {:?}", start.elapsed());
    }
}

/// Both are 0, but SymPy concludes from two powers of one number in them that
/// they are not. A proof that they are must not come before that
/// (`equals_or_expression` in `simplify/constant.rs`).
#[test]
fn sums_of_roots_where_sympy_is_wrong() {
    let power = "expand((cbrt(3) - sqrt(3)*I)**3)**Rational(1, 3) - cbrt(3) + sqrt(3)*I";
    let long = "(expand((sqrt(5)*I + 2*cbrt(5))**3)**Rational(1, 3) - sqrt(5)*I - 2*cbrt(5))*(2*cbrt(5) + 3)";
    let text = printed(&[
        "from sympy import *",
        // (`equals` looks at values at random points)
        "from sympy.core.random import seed",
        "seed(1)",
        &format!("print(({power}).equals(0))"),
        &format!("print(({long}).equals(0))"),
    ]);
    assert_eq!(text, "False\nFalse\n");
}

/// These never end in SymPy either: there are infinitely many poles.
#[test]
fn a_walk_through_all_poles_is_stopped() {
    let limit = Duration::from_millis(500);
    for code in [
        "is_convex(cot(x), x, domain=Interval(1, 2))",
        "is_convex(10*tan(2*x), x, domain=Interval(1, 2))",
        "[limit(cot(x), x, s) for s in singularities(cot(x), x)]",
    ] {
        let start = Instant::now();
        let got: Result<(), _> = run_within(limit, move || {
            let mut session = Session::default();
            for made in ["from sympy import *", "x = symbols('x')"] {
                session.run(made).expect("a definition");
            }
            session.run(code).map(|_| ()).map_err(Into::into)
        });
        assert_eq!(got, Err(rsympy::Error::TimeLimit), "{code}");
        assert!(start.elapsed() < 3 * limit, "{code}: {:?}", start.elapsed());
    }
}

/// What sessions of a homework program found (`oracle/homework.py`).
#[test]
fn own_printers_functions_of_functions_and_infinities() {
    let text = printed(&[
        "from sympy import *",
        "from sympy.printing.latex import LatexPrinter",
        "x = Symbol('x')",
        "class P(LatexPrinter):\n    def _print_Mul(self, e):\n        return '<' + super()._print_Mul(e) + '>'\n    def _print_NumberSymbol(self, e):\n        return 'N'",
        "print(P().doprint(2*x + pi*x/3 + sin(3*x)**2))",
        "for f in (sin, log, Abs):\n    try:\n        print(cos(f))\n    except TypeError:\n        print('TypeError')",
        "print(nsimplify(Mul(2, Mul(oo, E, evaluate=False), evaluate=False), rational=True))",
        "print(nsimplify(Eq(x, 1/Mul(2, oo, evaluate=False), evaluate=False), rational=True))",
        "print(nsolve(Eq(log(x, E, evaluate=False), 2.5), x, 1))",
    ]);
    assert_eq!(
        text,
        "<\\frac{\\pi x}{3}> + <2 x> + \\sin^{2}{\\left(<3 x> \\right)}\nTypeError\nTypeError\nTypeError\noo\nEq(x, 0)\n12.1824939607035\n"
    );
}

#[test]
fn an_answer_is_whole_or_an_error() {
    // (what SymPy prints)
    let text = printed(&[
        "from sympy.abc import *",
        "from sympy import *",
        "from sympy.combinatorics import Permutation",
        "from sympy.functions.combinatorial.numbers import nC, nT",
        "def kind(f):\n    try:\n        return f()\n    except Exception as e:\n        return type(e).__name__",
        "print(pi.is_number, gamma(5), I**2)",
        "A, B, C = symbols('A B C', commutative=False)",
        "print(factor_nc(x*A**(2**64)*B + y*A**(2**64)*C))",
        "print(kind(lambda: Permutation(size=2**64)), Permutation(size=3).size)",
        "print(kind(lambda: (5).to_bytes(-1, 'big')), kind(lambda: (5).to_bytes(3, 'big')))",
        "print([kind(lambda: Float(t)) for t in ('1e9223372036854775809', '1e-9223372036854775811', '0e99999999999')])",
        "print(kind(lambda: Float('1e9223372036854775809', '')))",
        "print(kind(lambda: pretty(Range(-5, 2**63))), pretty(Range(-5, 2**62), use_unicode=False))",
        "print(kind(lambda: '{:99999999999999999999999}'.format(1)), kind(lambda: [0]*2**64), kind(lambda: 'a' * -2**64))",
        "print(kind(lambda: int('9'*4301)), int('9'*4300) % 1009, kind(lambda: int('z'*4301, 36)), int('f'*5000, 16) % 1009)",
        "print(kind(lambda: list(Range(2**64, 10**30))), sorted(set(range(2000000)))[-1])",
        "print(kind(lambda: nC(Integer(5), 2)), nC(5, Integer(2)), kind(lambda: nT(Integer(10))), nT(10, 3))",
        "print(Poly(range(1, 4), x))",
    ]);
    let lines = [
        "True 24 -1",
        "A**18446744073709551616*(x*B + y*C)",
        "OverflowError 3",
        "ValueError b'\\x00\\x00\\x05'",
        "[1.00000000000000e+9223372036854775809, 1.00000000000000e-9223372036854775811, 0.0]",
        "ValueError",
        "OverflowError {-5, -4, ..., 4611686018427387903}",
        "ValueError OverflowError OverflowError",
        "ValueError 783 ValueError 897",
        "OverflowError 1999999",
        "TypeError 10 TypeError 8",
        "Poly(x**2 + 2*x + 3, x, domain='ZZ')",
    ];
    assert_eq!(text.lines().collect::<Vec<_>>(), lines);
}

#[test]
fn what_sympy_never_ends_is_not_cut_short() {
    rsympy::raw::install();
    let mut session = Session::default();
    for statement in [
        "from sympy import *",
        "from sympy.physics.quantum.gate import random_circuit",
        "from sympy.tensor.array.expressions import convert_matrix_to_array",
        "M = MatrixSymbol('M', 2, 2)",
    ] {
        assert!(session.run(statement).is_ok(), "{statement}");
    }
    for n in ["2**40", "2**64"] {
        for call in ["random_circuit(N, 2)", "convert_matrix_to_array(M**(N))"] {
            let got = session.run(&call.replace('N', n));
            assert!(got.is_err(), "{call} with {n}: {got:?}");
        }
    }
    // (an empty circuit is the number 1)
    assert!(session.run("assert random_circuit(-2**64, 2) == 1").is_ok());
}

/// What the examples of SymPy's documentation found when they were changed a
/// little: exponents without a limit, and what an array or a coordinate system
/// cannot be.
#[test]
fn huge_exponents_and_impossible_shapes() {
    // (what SymPy prints)
    let text = printed(&[
        "from sympy import *",
        "from sympy.diffgeom import CoordSystem, Manifold, Patch",
        "from sympy.tensor.array import permutedims",
        "def kind(f):\n    try:\n        return f()\n    except Exception as e:\n        return f'{type(e).__name__}: {e}'",
        "x = Symbol('x')\nn = 10**30",
        "print(expand(x**n*(x + 1)), together(1/x**n + 1), factor(3*x**n))",
        "patch = Patch('P', Manifold('M', 2))\nc = CoordSystem('c', patch, [x, x])",
        "print(kind(lambda: c.transformation(c)))",
        "A = Array(range(8), (2, 2, 2))",
        "print(Matrix(A).tolist(), kind(lambda: SparseMatrix(A)))",
        "print(Matrix(MutableDenseNDimArray([[1, 2], [3, 4]])).tolist())",
        "print(kind(lambda: permutedims(MatrixSymbol('M', 3, 3), [-1, 0])))",
        "print(kind(lambda: A[7, 0, 0]), kind(lambda: A.reshape(3)))",
    ]);
    let lines = [
        "x**1000000000000000000000000000001 + x**1000000000000000000000000000000 (x**1000000000000000000000000000000 + 1)/x**1000000000000000000000000000000 3*x**1000000000000000000000000000000",
        "BadSignatureError: Duplicate symbol x",
        "[[[0, 1], [2, 3], [4, 5], [6, 7]], [0, 0, 0, 0]] IndexError: list index out of range",
        "[[1, 2], [3, 4]]",
        "ValueError: Integers 0 through 0 must be present.",
        "ValueError: Index (7, 0, 0) out of border ValueError: Expecting reshape size to 8 but got prod((3,)) = 3",
    ];
    assert_eq!(text.lines().collect::<Vec<_>>(), lines);
}

#[test]
fn slips_and_numbers_of_another_kind() {
    // (what SymPy prints)
    let text = printed(&[
        "from sympy import *",
        "from sympy.holonomic.holonomic import HolonomicFunction, DifferentialOperators",
        "from sympy.integrals.quadrature import gauss_legendre, gauss_chebyshev_u",
        "from sympy.integrals.laplace import laplace_correspondence",
        "from sympy.functions.combinatorial.numbers import nP",
        "x, t, s, phi, theta = symbols('x t s phi theta')",
        "def kind(f):\n    try:\n        return f()\n    except Exception as e:\n        return type(e).__name__",
        "R, Dx = DifferentialOperators(QQ.old_poly_ring(x), 'Dx')",
        "print(HolonomicFunction(Dx**S(2) + 1, x, 0, [0, 1]).series(n=S(4)))",
        "print([kind(f) for f in (lambda: R - 1, lambda: x*R, lambda: Dx**S.Half, lambda: DifferentialOperators('Dx', QQ.old_poly_ring(x)), lambda: DifferentialOperators(QQ.old_poly_ring(x**2), 'Dx'), lambda: DifferentialOperators(ZZ, 'Dx'))])",
        "print(gauss_legendre(0, 5), gauss_chebyshev_u(3, 0)[0], pi.n(0), sqrt(2).evalf(-3))",
        "print(simplify(Ynm(2, -1, theta, phi)), nP('aab', -2), kind(lambda: sin(x).fdiff(-1)))",
        "y, Y = Function('y'), Function('Y')",
        "print(laplace_correspondence(laplace_transform(y(t).diff(t), t, s, noconds=False), {y: Y}))",
    ]);
    let lines = [
        "x - x**3/6 + O(x**4)",
        "['TypeError', 'TypeError', 'TypeError', 'AttributeError', 'TypeError', 'AttributeError']",
        "([], []) [0.e+0, 0, -0.e+0] 0.e+0 0.e+0",
        "-exp(-2*I*phi)*Ynm(2, 1, theta, phi) 0 ArgumentIndexError",
        "(s*LaplaceTransform(y(t), t, s) - y(0), -oo, True)",
    ];
    assert_eq!(text.lines().collect::<Vec<_>>(), lines);
}

#[test]
fn the_standard_library_answers_as_pythons() {
    let text = printed(&[
        "import re, heapq",
        "from collections import Counter, namedtuple",
        "from dataclasses import asdict, dataclass",
        // an empty match may follow another match, not another empty one
        "print(re.findall('x*', 'axxb'), re.sub('x*', '-', 'abxd'), re.split('b*', 'abc'))",
        "print(re.findall('(a)|b', 'abc'), re.sub('(a)(b)?', r'<\\1\\2>', 'abca'))",
        "P = namedtuple('P', 'x y', defaults=[3])",
        "class Q(P):\n    pass",
        "print(P(1), Q(1, 2), Q(1).y, P(2)._replace(x=5), hasattr(P(1), 'z'))",
        "print(Counter('abca'), Counter(a=2) + Counter('ab'))",
        "@dataclass(order=True)\nclass D:\n    x: int\n    y: int = 2",
        "print(D(1), D(1, 5), D(1) < D(2), asdict(D(3, y=4)))",
        "h = [5, 3, 8, 1, 9, 2]",
        "heapq.heapify(h)",
        "heapq.heappush(h, 0)",
        "print(h, heapq.heappop(h), h, heapq.nlargest(2, h), heapq.heappushpop(h, 4))",
        "print(list(heapq.merge([1, 4, 6], [2, 3, 9])))",
        "s = 'h\\u00e9llo' * 20",
        "print(s[1], s[-1], s[1:3], s[::-20], len(s), 'abc'[-2], 'abc'[5:])",
        "print(sorted([(1, 'b'), (1, 'a'), (0.5, 'z')]), (1, 2) < (1, 2.5), 'a' < 'B')",
    ]);
    let lines = [
        "['', 'xx', '', ''] -a-b--d- ['', 'a', '', 'c', '']",
        "['a', ''] <ab>c<a>",
        "P(x=1, y=3) Q(x=1, y=2) 3 P(x=5, y=3) False",
        "Counter({'a': 2, 'b': 1, 'c': 1}) Counter({'a': 3, 'b': 1})",
        "D(x=1, y=2) D(x=1, y=5) True {'x': 3, 'y': 4}",
        "[2, 3, 4, 5, 9, 8] 0 [2, 3, 4, 5, 9, 8] [9, 8] 1",
        "[1, 2, 3, 4, 6, 9]",
        "é o él ooooo 100 b ",
        "[(0.5, 'z'), (1, 'a'), (1, 'b')] True False",
    ];
    assert_eq!(text.lines().collect::<Vec<_>>(), lines);
}

/// An error on its way through loops, `finally`, `with`, generators, functions
/// and class bodies, with what Python prints.
#[test]
fn a_raised_error_goes_where_pythons_does() {
    let text = printed(&[include_str!("raised.py")]);
    assert_eq!(text, include_str!("raised.txt"));
}

/// A `range` of Python's, and what SymPy's functions for lists make of one.
#[test]
fn a_range_is_no_list() {
    let text = printed(&[include_str!("ranges.py")]);
    assert_eq!(text, include_str!("ranges.txt"));
}

/// Fractions, decimals, views of a dict, generators and texts given to SymPy.
#[test]
fn other_kinds_of_arguments() {
    let text = printed(&[include_str!("kinds.py")]);
    assert_eq!(text, include_str!("kinds.txt"));
}

/// From Python 3.12 on `sum` collects the rounding errors, whatever the
/// numbers come from.
#[test]
fn sums_of_floats_are_rounded_once() {
    let text = printed(&[
        "a = [0.1*i*i for i in range(50)]",
        "print(sum(a), sum(x for x in a), sum((x for x in a), 1), sum(iter([1, 0.1, 0.2, 2])))",
    ]);
    assert_eq!(
        text,
        "4042.5000000000005 4042.5000000000005 4043.5000000000005 3.3\n"
    );
}
