"""Calls that a person gets a little wrong (swapped arguments, a list or a
number for a set, half a step into a Range), and what SymPy makes of them.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_mistakes.py

Writes `oracle/diff/mistakes.json` in the form of `gen_diff_python_code.py`:
scripts and what they print. `crates/rsympy/tests/python_code.rs` runs them.
"""

import json
import pathlib
import warnings

from gen_diff_python_code import printed

OUT = pathlib.Path(__file__).resolve().parent / "diff/mistakes.json"

FIRST = """
from sympy import *
from sympy.abc import x,y,z,t,n
from sympy.solvers.simplex import lpmax,lpmin
from sympy.solvers.ode.systems import matrix_exp,dsolve_system
from sympy.solvers.ode.ode import constantsimp,classify_ode,classify_sysode
from sympy.solvers.polysys import solve_poly_system
from sympy.sets.sets import set_function
from sympy.discrete.recurrences import linrec,linrec_coeffs
from sympy.discrete.convolutions import convolution
f,g=symbols('f g',cls=Function)
"""

LINES = """
lpmax([x<=-1],x)
lpmin([x>=1],x)
lpmin([x>=1,y>=2],x+y)
matrix_exp(t,Matrix([[2,-5],[2,-4]]))
constantsimp({x,y},x*y+z)
classify_ode(f(x),Eq(f(x).diff(x),0))
dsolve(f(x),Eq(f(x).diff(x),0))
dsolve(f(x),f(x).diff(x)-f(x))
nsolve(314,cos(x)*cosh(x)-1)
nsolve(3,x**2-2)
nsolve(3.5,x,x**2-2)
nsolve(2,x**2-2,x)
nsolve(x,x**2-2,1)
solve_poly_system(x,[x*y-2*y,3*y**2-x**2],y)
solve_poly_system(x,y,[x*y-2*y,3*y**2-x**2])
set_function(Integers,Lambda(x,Abs(x)))
set_function(Interval(0,1),Lambda(x,x**2))
imageset(Integers,Lambda(x,Abs(x)))
imageset(Interval(0,1),Lambda(x,x**2))
FiniteSet(1,2).kind.kind
Interval(1,2).kind.kind
Interval(0,2).intersect(True)
Interval(0,2).intersect(3)
Interval(0,2).intersect([1,2])
Interval(0,2).union(3)
Interval(0,2).union([1,2])
Interval(0,2).is_disjoint(True)
Interval(0,2).is_disjoint(3)
Interval(0,2).is_disjoint([1,2])
Interval(0,2).isdisjoint({1,2})
Interval(0,2).is_subset(3)
Interval(0,2).is_subset([1,2])
Interval(0,2).is_superset(3)
Interval(0,2).is_proper_subset([1])
Interval(0,2).is_proper_superset([1])
Interval(0,2).symmetric_difference(3)
Interval(0,2).complement(3)
Interval(0,2).complement([1])
S.Integers.intersect(5 in S.Naturals)
Range([1,2],10,3)
Range(10,[1,2],3)
Range(0,10,[1])
Range([1,2,3])
Range(5)[Rational(1,2)]
Range(-oo,1)[-Rational(1,5)]
Range(5)['a']
Range(5)[x]
Range(0,10,2)[1.5]
convolution([1,2],[3,4],dps=0)
convolution([1,2],[3,4],dps=-3)
fft([1,2,3,4],dps=0)
ifft([10,7,3,4],dps=0)
ifft([10,7,3,4],dps=-15)
fft([1,2,3,4],dps=-1)
ifft([10,7,3,4],dps=1)
linrec_coeffs([1,2,-3],-1)
linrec([1,2],[1,1],-1)
linrec([1,2],[1,1],Rational(1,2))
solve(x,x**2-1)
solveset(x,x**2-1)
linsolve([x,y],[x+y-1,x-y])
rsolve(f(n),f(n+1)-f(n))
classify_sysode({'a':1})
dsolve_system([[Eq(f(x),exp(x)),Eq(g(x),exp(x))]],ics={f(0):1})
S.EmptySet.union(3)
S.EmptySet.union([1])
S.EmptySet.intersect([1])
S.UniversalSet.intersect(3)
S.UniversalSet.symmetric_difference(3)
S.UniversalSet.complement(3)
S.EmptySet.complement(3)
FiniteSet(1,2).union(3)
FiniteSet(1,2).union({3})
FiniteSet(1,2).union((3,4))
FiniteSet(1,2).intersect((1,2))
FiniteSet(1,2).intersect(x)
FiniteSet(1,2).intersection({1})
FiniteSet(1,2).intersection('x')
FiniteSet(1,2).symmetric_difference({1})
FiniteSet(1,2).symmetric_difference(FiniteSet(1))
FiniteSet(1,2).complement({1,2,3})
FiniteSet(1,2).complement('x')
FiniteSet(1,2).complement(x)
FiniteSet(1,2).complement({})
FiniteSet(1,2).union(None)
FiniteSet(1,2).intersect(None)
Range([],5)
Range(0,5,[])
Range([])
Range((1,2),5)
Range('a',5)
Range(5)[0.0]
Range(5)[-1.0]
Range(5)[-0.5]
Range(5)[7.5]
Range(5)[Rational(-7,2)]
Range(0)[0.5]
Range(0)['a']
Range(5)[Symbol('p',positive=True)]
Range(n,n+5)[Rational(1,2)]
Range(0,oo)[Rational(1,2)]
Range(5)[pi]
Range(5)[oo]
Range(5)[None]
Range(5)[S(2)]
Range(5)[S(2.0)]
Range(5)[I]
linrec_coeffs([1,2],-5)
linrec_coeffs([],-3)
linrec_coeffs([x,y],Rational(1,3))
linrec_coeffs([x,y],Rational(7,2))
linrec_coeffs(1,[x,y])
linrec_coeffs([x,y],None)
linrec_coeffs([x,y],S(3))
fft([1,2,3],dps=0)
fft([1.5,2,3],dps=-2)
ifft([1,2,3,4],dps=-1)
ifft([1.5,2],dps=0)
convolution([1.5,2+I],[3,4],dps=0)
set_function(3,Interval(0,1))
set_function(x,Interval(0,1))
set_function(FiniteSet(1),Lambda(x,x))
nsolve('x',1)
nsolve([1,2],x)
nsolve([x-1],[x],1)
nsolve(None,x,1)
nsolve(S(3),x,1)
nsolve(S(3),1)
nsolve(True,1)
nsolve(1,[x,y],[1])
solve_poly_system([x-1,y-2],x,y)
solve_poly_system([x-1,y-2],[x,y])
solve_poly_system([x-1,y-2],(x,y),x)
solve_poly_system(x-1,x)
constantsimp(x*y+z,{x,y})
constantsimp({x},x)
constantsimp(x,x)
constantsimp(x,3)
classify_ode(f(x).diff(x)-f(x),Eq(f(x),1))
classify_ode(f(x).diff(x)-f(x),x)
classify_ode(f(x).diff(x)-f(x),x>1)
dsolve(f(x).diff(x)-f(x),Eq(f(0),1))
dsolve(f(x).diff(x)-f(x),Eq(1,1))
matrix_exp(Matrix([[1,0],[0,1]]),x)
matrix_exp(x,x)
matrix_exp(3,x)
Symbol('x').kind.kind
Matrix([1]).kind.kind
Matrix([1]).kind.element_kind
S(1).kind.element_kind
Interval(1,2).kind.element_kind.element_kind
S(1).kind.name
matrix_exp([[1,2],[3,4]],x)
nsolve([x-1,y-1],[x,y],[1,1])
nsolve([x-1,y-1],[x,y],[1])
nsolve([x-1,y-1],(x,y),(1,1,1))
nsolve([x*x-1],[x],[2])
linrec_coeffs([x,y],S(-3))
"""


def main():
    warnings.simplefilter("ignore")
    lines = LINES.split("\n")[1:-1]
    cases = []
    for i in range(0, len(lines), 12):
        text = FIRST.lstrip()
        for line in lines[i:i + 12]:
            text += f"try:\n    print({line})\nexcept Exception as e:\n    print(type(e).__name__)\n"
        shown = printed(text)
        assert shown[1] is None, shown
        cases.append([text, *shown])
    OUT.write_text(json.dumps(cases, indent=0) + "\n")
    print(f"wrote {OUT}: {len(lines)} calls")


if __name__ == "__main__":
    main()
