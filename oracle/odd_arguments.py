"""Calls with arguments that a person can get wrong, or that take a road which
few calls take: most end in an error, and the error must be SymPy's.
(from `docs_variations.py`: what differed once)"""

IMPORTS = """from sympy import *
from sympy.abc import a, b, c, k, w, x, y, z, A, B
from sympy.codegen.ast import aug_assign
from sympy.codegen.cfunctions import hypot
from sympy.crypto.crypto import *
from sympy.logic.boolalg import ANFform, anf_coeffs, bool_minterm, gateinputcount, truth_table
from sympy.logic.inference import pl_true, satisfiable
from sympy.logic.algorithms.dpll import dpll_satisfiable
from sympy.parsing.mathematica import parse_mathematica
from sympy.plotting import plot, plot3d
from sympy.plotting.utils import _check_arguments
from sympy.utilities.iterables import reshape, take
def show(f):
    try:
        print(repr(f()))
    except Exception as e:
        print(type(e).__name__)
"""

CALLS = {
    "cryptography": """
        rsa_public_key(61, -53, 17)
        rsa_public_key(Integer(61), Integer(53), Integer(17))
        rsa_public_key(61, -3, 17, totient="Carmichael", index=1)
        rsa_public_key(0, 53, 17, totient="Carmichael", index=0)
        rsa_private_key(61, 53, 0)
        encipher_rsa(12, rsa_public_key(4, 6, 2))
        encipher_rsa((3233, 17), 12)
        encipher_shift(1, "ATTACK")
        encipher_affine("ATTACK", (Integer(3), Integer(1)))
        encipher_affine((3, 1), "ATTACK")
        encipher_vigenere("KEY", 5)
        encipher_hill("ATTACK", Matrix([[1, 2], [3, Rational(1, 2)]]))
        encipher_hill("ATTACK", Matrix([1, 2]))
        encipher_railfence("hello world", -2)
        encipher_railfence("hello world", Integer(3))
        decipher_railfence("horel ollwd", 0)
        dh_private_key(-3)
        elgamal_private_key(-3, seed=[3])
        encipher_kid_rsa(3, kid_rsa_public_key(1, 2, Integer(1), 1))
        lfsr_autocorrelation([1, 0, 1], 0, 1)
    """,
    "logic": """
        pl_true({A: True}, A & B)
        pl_true(A & B, {A: True})
        satisfiable({A: True})
        dpll_satisfiable({A: True})
        (A & B).equals(True)
        (A & B).equals(true)
        (A & B).equals(1)
        gateinputcount(5)
        bool_minterm([1, 0, -1], [x, y, z])
        list(truth_table([x, y], x >> y))
        anf_coeffs([1, 0, 1])
        SOPform([x, y], [[1, 0, 1]])
        SOPform([x, y, z], [[1, 0, Integer(1)], [0, 0, 1]], [[1, 1, 7]])
        POSform([x, y], [{x: 5}])
        ANFform([x, y], [1, 2])
    """,
    "code and text": """
        aug_assign("*", x, y)
        aug_assign(x, "*", y)
        hypot(x, y).diff(hypot(x, y))
        parse_mathematica(x)
        parse_mathematica(x**2 + 1)
        lambdify([x, y, y], x + y)
        lambdify((x, x), x)
        eval("lambda x, x: 1")
    """,
    "plots": """
        plot3d(x**2, (x**2, -5, 5), (y, -5, 5), show=False)
        plot3d(x**2 + y, (x, -5, 5), (y + 1, -5, 5), show=False)
        plot(x**2, (x**2, -5, 5), show=False)
        _check_arguments([x, x**2], -1, 1)
        _check_arguments([x, x**2], 1, -1)
    """,
    "integers": """
        nextprime(2.5)
        nextprime(-3.7)
        nextprime(Rational(27, 2))
        reduced_totient({61: 1, -3: 1})
        reduced_totient({0: 1, 53: 1})
        reshape([1, 2, 3], [Rational(1, 2)])
        take([1, 2, 3], Integer(2))
    """,
    "matrices of lambdify": """
        lambdify(x, x**2)(Matrix([1, 2]))
        lambdify(x, x**2)(lambdify(x, Matrix([x, x + 1]))(1))
        lambdify(x, x**2 + 3*x - 1)(lambdify(x, Matrix([[x, x/3], [0.1*x, I*x]]))(1.3))
        lambdify(x, Matrix([[x, x/3], [0.1*x, 2]]))(1.3)**5
        lambdify(x, Matrix([[x, x/3], [0.1*x, 2]]))(1.3)**0
        lambdify(x, Matrix([[x, x/3], [0.1*x, 2]]))(1.3)**0.5
        lambdify(x, Matrix([[x, x/3], [0.1*x, 2]]))(1.3)*lambdify(x, Matrix([x, I]))(0.7)
        lambdify(x, Matrix([x, I]))(0.7)*lambdify(x, Matrix([[x, x/3], [0.1*x, 2]]))(1.3)
        lambdify(x, Matrix([x, I]))(0.7) + lambdify(x, Matrix([[x, x/3]]))(1.3)
        lambdify(x, Matrix([x, I]))(0.7) - lambdify(x, Matrix([x, I]))(0.7)
        lambdify(x, Matrix([x, I]))(0.7)/lambdify(x, Matrix([x, I]))(0.7)
        lambdify(x, Matrix([x, I]))(0.7)/3
        3 - lambdify(x, Matrix([x, I]))(0.7)
        -lambdify(x, Matrix([x, I]))(0.7)*2
        Integer(3)*lambdify(x, Matrix([x, 2]))(0.7)
        Integer(3) + lambdify(x, Matrix([x, 2]))(0.7)
        lambdify(x, Matrix([x, 2]))(0.7) + x
        lambdify(x, Matrix([x, 2]))(0.7)*pi
    """,
}


def scripts():
    for calls in CALLS.values():
        lines = [line.strip() for line in calls.strip().splitlines()]
        yield IMPORTS + "".join(f"show(lambda: {line})\n" for line in lines)
    # what programs that read typed answers begin with
    yield """from sympy.parsing.sympy_parser import *
from keyword import iskeyword, kwlist
import keyword
rules = standard_transformations + (implicit_multiplication_application, convert_xor)
for text in ("2x^2 sin x", "x y", "lambda", "3 x!", "sin 2x"):
    try:
        print(parse_expr(text, transformations=rules))
    except Exception as e:
        print(type(e).__name__)
print([w for w in ("if", "x", "None", "none") if iskeyword(w)], keyword.iskeyword("in"), len(kwlist))
"""
