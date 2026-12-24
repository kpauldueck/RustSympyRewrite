"""Differential vectors for sympy.parsing.autolev.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_autolev.py

Writes oracle/diff/core_autolev.json, replayed by
crates/rsympy-core/tests/diff_autolev.rs: programs, `include_numeric`, and
what `parse_autolev` makes of them (the Python source, or the exception).
They are SymPy's own examples, programs written for the branches of
`_listener_autolev_antlr.py`, statements put together at random, and
examples with tokens lost, doubled or swapped.

`python oracle/gen_diff_autolev.py SEED FACTOR DIR` writes FACTOR times as
many random programs of another seed to DIR/core_autolev.json, for a
throwaway run with RSYMPY_DIFF_DIR.
"""

import pathlib
import random
import re
import sys
import warnings

import antlr_runtime  # noqa: F401  (before SymPy looks for antlr4)
import sympy
from antlr4.error.ErrorListener import ConsoleErrorListener
from sympy.parsing.autolev import parse_autolev

import exprenc
from exprenc import vector, write


STRESS = len(sys.argv) > 1
R = random.Random(int(sys.argv[1]) if STRESS else 0)
FACTOR = float(sys.argv[2]) if STRESS else 1
EXAMPLES = pathlib.Path(sympy.__file__).parent / "parsing/autolev/test-examples"
VECTORS = []
SEEN = set()

ConsoleErrorListener.syntaxError = lambda *args: None
warnings.simplefilter("ignore")


def add(code, numeric=False):
    if (code, numeric) not in SEEN:
        SEEN.add((code, numeric))
        VECTORS.append(vector("parse_autolev", [code, numeric], parse_autolev))


# What most statements need: something of every kind.
WORLD = """\
NEWTONIAN N
FRAMES A, B
BODIES C, D
PARTICLES P, Q
POINTS O, S
CONSTANTS G, L, M{2}, K+, H-
VARIABLES X, Y', Z''
MOTIONVARIABLES' U{2}', W'
SPECIFIED F
"""

DECLARATIONS = """\
CONSTANTS A
CONSTANTS A, B+, C-, D
CONSTANTS A = 3, B = 9.81, C
CONSTANTS A = 3*2, B = A + 1
CONSTANTS A{3}, B{2,2}, C{2:4}, D{1:2, 2:3}, E{0:1, 0:1}
CONSTANTS A{0}, B{2,0}, C{0,2}, D{3:1}
CONSTANTS A{2}+
CONSTANTS A{2}=3
CONSTANTS A+=3
CONSTANTS A'
CONSTANTS A{1:2, 1:2, 1:2}
CONSTANTS A{2}\\nA1 = A2\\nA = 1
COMPLEX ON\\nCONSTANTS A, B+
COMPLEX OFF\\nCONSTANTS A, B+, C-
COMPLEX MAYBE\\nCONSTANTS A
COMPLEX MAYBE\\nCONSTANTS A = 3
COMPLEX\\nCONSTANTS A
CONSTANT A\\nVARIABLE B\\nFRAME C\\nPARTICLE D\\nPOINT E\\nMOTIONVARIABLE F
VARIABLES X
VARIABLES X, Y', Z''
VARIABLES X'''
VARIABLES X{2}, Y{2}', Z{2}''
VARIABLES X{2,2}, Y{2:3}, Z{1:2,3:4}'
VARIABLES X{0}, Y{2,0}, Z{0:1,0:1}
VARIABLES X{0}, Y'
VARIABLES X+
VARIABLES X+'
VARIABLES X = 3, Y = X
VARIABLES X = 3
VARIABLES X', Y = X'*2
VARIABLES A\\nVARIABLES X'' = A, Y
VARIABLES' X, Y'
SPECIFIED F, G', H{2}
SPECIFIEDS F = X
VARIABLES X, Y\\nSPECIFIED F = X^2, G' = X*Y, H
MOTIONVARIABLES Q{2}, U{2}
MOTIONVARIABLES' Q{2}', U{2}'
MOTIONVARIABLES'' Q{2}'', U{1:2}'
IMAGINARY J
IMAGINARY J, I
IMAGINARY J{2}
IMAGINARY J = 3
FRAMES A, B{2}, C{2:3}, D{2,2}, E{1:2,0:1}
FRAMES A{0}, B{2,0}, C{0,2}
FRAMES A'
FRAMES A{2}+
NEWTONIAN N
NEWTONIAN N{2}
NEWTONIAN N\\nBODIES A, B{2}, C{0:1}, D{2,2}
BODY A
BODIES A\\nNEWTONIAN N\\nBODIES B
BODIES A = 3
PARTICLES A, B{2}, C{1:2,1:2}
POINTS A, B{2}, C{1:2,0:2}
BODIES A\\nPOINTS A\\nPARTICLES A\\nFRAMES A
frames a, b\\nNewtonian n\\nVariables x', Y\\nx = y
FRAMES A\\nA_A = 3
VARIABLES A{2,2}\\nA11 = A12 + A21
CONSTANTS IN, IS
CONSTANTS T\\nX = T
CONSTANTS PI\\nX = PI
MOTIONVARIABLES X{1:0}
CONSTANTS X{1:1}, Y{01:02}
VARIABLES A_B, C_D'\\nX = A_B + C_D'
"""

# Each is run after WORLD.
STATEMENTS = """\
E = X + Y - Z*2/3
E = X^2^3 + (X+Y)^-1
MASS P = 2^3
MASS P = 2^3*(4-1)
E = IN + 2
IN = 3\\nE = IN
E = -X^2
E = -3*-4
E = 3
E = 3.5E-07 + 1.5E3 + 2.0E0 + 1.0E-00 + .5E10
E = .5 + 3.
E := X
E += X
E -= X
E *= X
E /= X
E ^= X
E = X\\nE += 1\\nE' = 3
X = Y
X' = Y
Y' = X
Y := X + 1
F = X
U1 = X
U1 = U2
U1' = U2
U2 = U1'
U1' = U2'
U1' = X
U1' = U2 + 1
U1' = NOPE
U1' = 3
W = U1\\nW' = U1
E = NOPE
E = NOPE*2
E = NOPE + 2
E = (NOPE)
NOPE
G = NOPE^2
E = T
E = T^2 + PI
E = PI'
E = X''
E = Z'' + Y' + U1'
E = X > Y
A> = 0>
A> = 1>>
A> = A1>
A> = X*A1> + Y*B2> + A3>*C1>
A>> = X*A1>*A1> + A2>*A3>
A> := A1>
A> += A1>
A_B_C_D> = A1>
A_B_C_D> := A1>
V> = -A1>
V> = -(A1>)
E> = A1>*(A2>+A3>)
E> = A1>^A2>
E> = NOPE>
E = A1>
E = X:Y
E = [X, Y]
E = [X, Y; 1, 2]
E = [X; Y; Z]
E = [X, Y; 1]
E = [X]
E = [NOPE, X]
E = [[X, Y]; [1, 2]]
E = [X, Y]*2\\nH2 = E + 1
E = [1, 2; 3, 4]\\nH2 = E[1,2] + E[2]
E = 2*[1, 2]
E = -[1, 2]
E = ([1, 2])
E = [1, 2]^2
E = X[1]
E = X[Y]
E = X[Y, 2]
E = X[2, Y]
E = X[Y, Z]
E = X[1, 2, 3]
E = NOPE[1]
E = X[NOPE]
E = NOPE[1, NOPE]
E[1] = X\\nE[2] = Y\\nE[3] = 2
E[X] = 3
E[2] = X
E[1,1] = X
X[1,2] = Y
X[Y,Z] = Y
X[Y,2] := Y
X[1,Y] ^= Y
X[NOPE,Y] = Y
X[1] = NOPE
X[1,2,3] = Y
E[1] := 3
E[01] = 3
E = X{3}
E = {1:2}
E = X{1:2}
A_B = [1, 0, 0; 0, 1, 0; 0, 0, 1]
A_C = E
C_D = [1, 2]
C_A = 3
A_X = 3\\nE = A_X
A_NOPE = 3
A_P = 3
E = A_B
E = C_D*A_C
E = A_P
E = P_A
E = P_O
E = A_NOPE
E = A_B_C
E = A_B_C = 3
E = A_B'
P_O_P> = X*A1>
P_O_P> := X*A1>
P_O_S> = 0>
P_P_Q> = L*B1>
P_P_CO> = L*B1>
P_A_P> = L*B1>
P_P_A> = L*B1>
P_NOPE_A> = L*B1>
P_O_P> = NOPE
P_O_A> = NOPE
W_A_N> = X*A3>
W_C_N> = X*A3>
W_A_D> = X*A3>
W_P_N> = X*A3>
W_A_NOPE> = 0>
ALF_A_N> = X*A3>
ALF_C_D> = X*A3>
V_O_N> = X*A1>
V_P_N> = X*A1>
V_CO_N> = X*A1>
V_A_N> = X*A1>
V_P_NOPE> = 0>
A_O_N> = X*A1>
A_P_C> = X*A1>
A_A_N> = X*A1>
V_O_N> = 0>
I_C_CO>> = X*A1>*A1>
I_C_O>> = X*A1>*A1>
I_C_NOPE>> = X*A1>*A1>
I_P_O>> = X*A1>*A1>
I_NOPE_O>> = X*A1>*A1>
I_A_O>> = X*A1>*A1>
Z_A_B> = A1>
FORCE_O> = X*A1>
FORCE_P> = X*A1>\\nFORCE_P> = Y*A2>
FORCE_A> = A1>
TORQUE_A> = A1>
TORQUE_C> = A1>
FORCE_NOPE> = A1>
FORCE_P> = NOPE
V_X> = A1>\\nW2> = V_X>
E = P_O_P>
E = P_P_Q>
E = P_P_A>
E = P_A_P>
E = P_CO_O>
E = W_A_N>
E = W_C_D>
E = W_P_A>
E = W_A_P>
E = ALF_A_C>
E = V_O_N>
E = V_P_A>
E = V_C_A>
E = V_P_NOPE>
E = A_P_N>
E = A_O_C>
E = A_CO_N>
E = I_C_O>>
E = Z_A_B>
E = A_B>
E = A_B_C_D>
SIMPROT(N, A, 3, X)
SIMPROT(N, C, 1, X)
SIMPROT(C, D, 2, X^2)
SIMPROT(N, A, -1, X)
SIMPROT(N, A, -2, X)
SIMPROT(N, A, -3, 30)
SIMPROT(N, A, 3, 30)
DEGREES OFF\\nSIMPROT(N, A, 3, 30)
DEGREES ON\\nSIMPROT(N, A, 3, 30)
SIMPROT(N, A, A1>, 30*2)
SIMPROT(N, A, -A1>, X)
SIMPROT(N, A, X*A1>, X)
SIMPROT(P, A, 3, X)
SIMPROT(P, A, A1>, X)
SIMPROT(N, P, 3, X)
SIMPROT(N, NOPE, 3, X)
SIMPROT(N, A, 3)
SIMPROT(N, A)
SIMPROT()
ANGVEL(A, B)
ANGVEL(A, C)
ANGVEL(A, NOPE)
ANGVEL(A)
V2PTS(N, A, O, P)
V2PTS(N, C, P, S)
A2PTS(N, A, O, P)
A2PTS(N, D, O, P)
V2PT(N, A, O, P)
V1PT(N, A, O, P)
A1PT(N, A, O, P)
V2PTS(N, P, O, P)
V2PTS(N, A, O, A)
V2PTS(N, A, A, O)
V2PTS(NOPE, A, O, P)
V2PTS(N, A, NOPE, P)
V2PTS(N, A, O)
GRAVITY(G*N1>)
GRAVITY(G*N1>)\\nGRAVITY(X*N2>)
GRAVITY(NOPE)
GRAVITY()
POINTS P\\nGRAVITY(G*N1>)
FRAMES C\\nGRAVITY(G*N1>)
FORCE(O/P, X*A1>)
FORCE(P/Q, X*A1>)\\nFORCE(P/Q, Y*A2>)\\nFORCE(P, A3>)\\nFORCE(P, A3>)\\nZERO = FR()
TORQUE(A/B, X*A1>)
TORQUE(C/B, X*A1>)
TORQUE(B/C, X*A1>)
FORCE(NOPE/P, X*A1>)
FORCE(P, X*A1>)
FORCE(A, X*A1>)
FORCE(C, X*A1>)
FORCE(O*2, X*A1>)
FORCE(O/P/Q, X*A1>)
FORCE(O/P, NOPE)
FORCE(O/P)
MASS P = M1
MASS P = 3
MASS P = 3.5*2
MASS P = NEW
MASS P = NEW = 3
MASS P = NEW = X
MASS P = X+NEW
MASS C = M1, D = M2, P = G*2
MASS NOPE = 3
MASS A = 3
MASS P = NEW = NOPE
MASS P = -(X=Y)
MASS P = 2.0E3
INERTIA C, I1, I2, I3
INERTIA C, 1, 2, 3
INERTIA C, X, 2.5, 3, G, K, H
INERTIA C, 1, 2, 3, 4, 5, 6, 7
INERTIA C_O(D), 1, 2, 3
INERTIA C_O(A), X, Y, Z, NEW
INERTIA C_CO(A), X, Y, Z, NEW
INERTIA C_NOPE(A), X, Y, Z
INERTIA C(A), X, Y, Z
INERTIA P, X, Y, Z
INERTIA NOPE, X, Y, Z
INERTIA C, 1
INERTIA C, NOPE^2
E = EXPAND((X+Y)^2)
E = EXPAND((X+Y)^2, 1:2)
E = EXPAND([X, Y])
E = [X, Y]\\nH2 = EXPAND(E)\\nEXPAND(E)\\nEXPAND(E, 1:2)
E = X\\nEXPAND(E)
EXPAND(X)
EXPAND(X+Y)
EXPAND(NOPE)
EXPAND()
E = FACTOR(X^2-Y^2, X)
E = FACTOR([X, Y], X)
E = [X, Y]\\nH2 = FACTOR(E, X)\\nFACTOR(E, X)
E = X\\nFACTOR(E, X)
FACTOR(X)
E = FACTOR(X)
E = D(X^2, X)
E = D([X, Y], X)
E = D(X*A1>, X, A)
E = D(X*A1>, X, C)
E = D(X*A1>, X, NOPE)
E = D(X)
E = DT(X^2)
E = DT([X, Y])
E> = DT(X*A1>, A)
E> = DT(X*A1>)
E> = DT(X*A1>, NOPE)
E> = DT(P_O_P>, N)
E = DT([X*A1>, A2>])
E = EXPLICIT(X)
X = 3\\nE = EXPLICIT(X^2)
X = 3\\nY = X\\nE> = EXPLICIT(X*A1>)
X = 3\\nEXPLICIT(P_O_P>)
X = 3\\nP_O_P> = X*A1>\\nEXPLICIT(V_P_N>)\\nEXPLICIT(A_P_N>)\\nEXPLICIT(W_A_N>)\\nEXPLICIT(P_O_P>)
X = 3\\nE = Y\\nEXPLICIT(E)
X = 3\\nEXPLICIT(P_O_NOPE>)
EXPLICIT(X)
X = 3\\nEXPLICIT(A_B)
E = TAYLOR(X^2, 0:2, X=0)
E = TAYLOR(X*Y, 0:2, X=0, Y=1)
E = TAYLOR(X*Y, 2, X=0, Y=1)
E = TAYLOR(X*Y, 0:2)
E = TAYLOR(X*Y, 0:2, X)
E = TAYLOR(X*Y)
E = EVALUATE(X^2, X=3)
E = EVALUATE(X^2+Y, X=3, Y=2)
E = EVALUATE([X, Y], X=3)
E = EVALUATE(X)
X = 3\\nE = EVALUATE(X^2+Y, X=3, Y=2)
E = EVALUATE(X, X)
E = EVALUATE(X, X=NOPE)
E = POLYNOMIAL([1, 2, 3], X)
E = POLYNOMIAL([1, 2, 3])
E = ROOTS(POLY, X, 2)
E = ROOTS(X^2-1, X, 2)
E = ROOTS([1; 2; 3; 4])
E = [1; 2]\\nH2 = ROOTS(E)
E = TRANSPOSE([1, 2])\\nH2 = E*2\\nEXPAND(H2)
E = INV([1, 2; 3, 4])
E = INVERSE([1, 2; 3, 4])
E = INV(NOPE)
E = EIG([1, 2; 3, 4])
E = [1, 2; 3, 4]\\nEIG(E, EVAL, EVEC)\\nH2 = EVAL
EIG([1, 2; 3, 4], EVAL, EVEC)
EIG([1, 2; 3, 4], EVAL)
E = DIAGMAT(3, 1)
E = DIAGMAT(3, 2, X)
E = DIAGMAT(0, X)
E = DIAGMAT(X, 1)
E = DIAGMAT(3)
E = DIAGMAT(1, 2, 3, 4)
E = COLS([1, 2; 3, 4])
E = COLS([1, 2; 3, 4], 2)
E = COLS([1, 2; 3, 4], X)
E = COLS([1, 2; 3, 4], 1, 2)
E = COLS([1, 2; 3, 4], 1:2, 1)
E = COLS([1, 2; 3, 4], 1, 2:4, X, 3)
E = ROWS([1, 2; 3, 4])
E = ROWS([1, 2; 3, 4], 2)
E = ROWS([1, 2; 3, 4], 1, 2:4, 3)
E = ROWS([1, 2; 3, 4], 0:1, 4:2)
E = ROWS([1, 2; 3, 4], X:3, 1)
E = DET([1, 2; 3, 4]) + TRACE([1, 2; 3, 4])
E = ELEMENT([1, 2; 3, 4], 1, 2)
E = ELEMENT([1, 2; 3, 4], X, 2)
E = ELEMENT([1, 2; 3, 4], 1)
E = COS(X) + SIN(X) + TAN(X) + COSH(X) + SINH(X) + TANH(X)
E = ACOS(X) + ASIN(X) + ATAN(X) + LOG(X) + EXP(X) + SQRT(X)
E = FACTORIAL(X) + CEIL(X) + FLOOR(X) + SIGN(X) + SQR(X) + LOG10(X)
E = ATAN2(X, Y) + INT(X) + ROUND(X) + ABS(X)
E = MAX(X, Y, 3) + MIN(X, Y)
E = MAX()
E = MAX(NOPE, X)
E = MAX([1, 2], (X))
E = COS()
E = COS(NOPE)
E = ATAN2(X)
E = COEF(X^2+Y, X)
E = COEF([X, Y], [U1, U2])
E = COEF([X; Y], [U1; U2; W])
E = COEF([X; Y], X)
E = [X; Y]\\nH2 = COEF(E, [X, Y])\\nH3 = COEF(E, E)
E = COEF(X)
E = COEF([X, NOPE], [X, Y])
E = EXCLUDE(X^2+Y, X)
E = INCLUDE(X^2+Y, X)
E = EXCLUDE([X, Y], X)
E = INCLUDE([X, Y], X)
E = INCLUDE([X, Y])
X = Y^2\\nE = RHS(X)
E = RHS(X)
E = RHS(NOPE)
E = ARRANGE(X^2+Y, 2, X)
E = ARRANGE([X, Y], 2, X)
E = [X, Y]\\nARRANGE(E, 2, X)
E = X\\nARRANGE(E, 2, X)
ARRANGE(X, 2)
E = REPLACE(X^2+Y, X=3)
E = REPLACE(SIN(X)+Y, SIN(X)=3, Y=2)
E = REPLACE([X, Y], X=3, Y)
E = REPLACE(X, NOPE=3, Y=2)
E = REPLACE(X)
E = DOT(A1>, B1>)
E = DOT(A1>, [B1>, B2>])
E = DOT(A1>, [B1>; B2>; B3>])
E = [A1>, A2>]\\nH2 = DOT(X*A1>, E)
E = DOT(A1>, X)
E = DOT(A1>)
E> = CROSS(A1>, B1>)*A1>
E> = CROSS(A1>, B1>) + 1
E = MAG(X*A1>)
E = MATRIX(A, X*A1>)
E = MATRIX(C, X*A1>)
E = MATRIX(P, X*A1>)
E = MATRIX(NOPE, X*A1>)
E> = VECTOR(A, [1, 2, 3])
E> = VECTOR(C, ROWS([1, 2; 3, 4], 1))
E> = VECTOR(P, [1, 2, 3])
E> = VECTOR(P, NOPE)
E>> = EXPRESS(1>>, A)
E>> = EXPRESS(1>>, C)
E>> = EXPRESS(1>>, P)
E> = EXPRESS(A2>, B)
E> = EXPRESS(A2>, C)
E> = EXPRESS(X*A2>+B1>, B)
E> = EXPRESS(V_O_N>, B)
E> = EXPRESS(NOPE, A)
E> = EXPRESS((A2>), A)
E> = EXPRESS(X, A)
E> = EXPRESS(A2>, NOPE)
E> = EXPRESS(A2>)
E>> = EXPRESS(I_P_O>>, A)
E>> = EXPRESS(I_C_O>>, A)
E>> = EXPRESS(I_A_O>>, A)
E>> = EXPRESS(I_P_NOPE>>, A)
INERTIA C, 1, 2, 3\\nE>> = EXPRESS(I_C_O>>, A)\\nH2>> = EXPRESS(I_C_CO>>, C)
INERTIA C_O(A), 1, 2, 3\\nE>> = EXPRESS(I_C_O>>, A)\\nH2>> = EXPRESS(I_C_CO>>, C)\\nH3>> = EXPRESS(I_C_S>>, C)
INERTIA C, 1, 2, 3\\nINERTIA D_S(B), 1, 2, 3\\nE>> = EXPRESS(INERTIA(O), A)
INERTIA C, 1, 2, 3\\nE>> = EXPRESS(INERTIA(O, C, P), A)
E>> = EXPRESS(INERTIA(O, P), A)
E>> = EXPRESS(INERTIA(O, A), A)
E>> = EXPRESS(INERTIA(O), A)
E>> = EXPRESS(INERTIA(), A)
E>> = EXPRESS(INERTIA(NOPE, P), A)
E = INERTIA(O)
EXPRESS(A2>, B)
EXPRESS(P_O_P>, A)
EXPRESS(P_O_P>, C)
EXPRESS(V_O_N>, A)
EXPRESS(A_O_N>, C)
EXPRESS(W_A_N>, C)
EXPRESS(P_O_P>, NOPE)
E> = A1>\\nEXPRESS(E>, B)
E = CM(O)
E = CM(O, P)
E = CM(O, P, C)
E = CM(P)
E = CM(C, P, D)
E = CM(O, NOPE)
E = CM(NOPE)
E = PARTIALS(V_O_N>, U1)
E = PARTIALS(V_P_N>, U1, U2)
E = PARTIALS(V_A_N>, U1)
E = PARTIALS(V_O_N>, NOPE)
E = PARTIALS(E>, U1)
E = PARTIALS(V_O_N>)
U1' = U2\\nE = PARTIALS(V_O_N>, U1)
U1' = U2\\nE = PARTIALS(V_O_N>, U2)
E> = UNITVEC(A1>+A2>)
E = UNITS(DEG, RAD)
E = UNITS(RAD, DEG)*2
E = UNITS(RAD, RAD)
E = UNITS(M, KM)
E = UNITS(DEG)
E = MASS()
E = MASS(P)
E = MASS(P, C, Q)
E = MASS(P, NOPE)
E = MASS(NOPE)
E = NOPE(X)
E = NOPE(X)*2
NOPE(X)
KANE()
KANE(X)
E = FR()
E = FR() + FRSTAR()
E = FRSTAR()
E = FR()\\nH2 = FRSTAR()
E = FR()\\nU1' = U2\\nH2 = FRSTAR()
U1' = U2\\nE = FR() + FRSTAR()
U1' = U2\\nU2' = W\\nGRAVITY(G*N1>)\\nE = FR() + FRSTAR()\\nKANE()
U1' = U2\\nU2 = U1'\\nW' = W\\nE = FR()
DEPENDENT[1] = U1 + U2\\nCONSTRAIN(DEPENDENT[U1])\\nE = FR() + FRSTAR()
DEPENDENT[1] = X\\nCONSTRAIN(DEPENDENT[U2, W])\\nU1' = U2\\nE = FR() + FRSTAR()
DEPENDENT[1] = X\\nCONSTRAIN(DEPENDENT[U1'])\\nE = FR() + FRSTAR()
CONSTRAIN(AUXILIARY[U1])
CONSTRAIN(U1)
CONSTRAIN([U1, U2])
CONSTRAIN(DEPENDENT[NOPE])
CONSTRAIN()
SOLVE(X, Y)
E = [X; Y]\\nSOLVE(E, X, Y)\\nH2 = RHS(X) + RHS(Y)
SOLVE(X+Y-1, X)\\nH2 = EXPLICIT(X)
SOLVE([X; Y], [X, Y])
SOLVE(NOPE, X)
SOLVE()
SAVE FILE.ALL
UNITSYSTEM KG, METER, SEC
UNITS X = M
ENCODE X, Y
AUTOZ ON
AUTOZ
DIGITS 7
BEEPSOUND 1.5E3
INPUT X = 3, Y = 2
INPUT X = 30 DEG, Y = 2 M
INPUT X = T
INPUT NOPE = NOPE
INPUT U1' = 3
INPUT Y'=3
INPUT X = Y*2
INPUT T = 3
OUTPUT T, X
OUTPUT X M, Y DEG
E = T
"""

CODES = """\
E = [X; Y]\\nINPUT G = 2, L = 3\\nCODE ALGEBRAIC(E, X, Y) SOLVE.C
E = [X; Y]\\nINPUT G = 2 M\\nCODE ALGEBRAIC(E, X, Y) SOLVE.C
E = [X; Y]\\nCODE ALGEBRAIC(E) SOLVE.C
CODE ALGEBRAIC() SOLVE.C
CODE ALGEBRAIC(NOPE, X) SOLVE.C
E = [X; Y]\\nINPUT G = 2, L = 3 DEG, X = 3, Y = 4 DEG, NOPE = 3\\nCODE NONLINEAR(E, X, Y) SOLVE.C
E = [X; Y]\\nINPUT G = 2, X = 3 M\\nCODE NONLINEAR(E, X) SOLVE.C
E = [X; Y]\\nCODE NONLINEAR(E, NOPE) SOLVE.C
CODE NONLINEAR() SOLVE.C
CODE DYNAMICS() SOLVE.C
INPUT TFINAL = 10\\nCODE DYNAMICS() SOLVE.C
INPUT TFINAL = 10, INTEGSTP = 0.1\\nCODE DYNAMICS() SOLVE.C
INPUT TFINAL = 10 SEC, INTEGSTP = 0.1 T\\nCODE DYNAMICS() SOLVE.C
INPUT TFINAL = 10, INTEGSTP = 0.1, G = 1\\nCODE DYNAMICS() SOLVE.C
INPUT TFINAL = 10, INTEGSTP = 0.1, G=1, L=2 M, M1=3, M2=4, K=5, H=6\\nCODE DYNAMICS() SOLVE.C
INPUT TFINAL = 10, INTEGSTP = 0.1, X = 3, F = 2\\nCODE DYNAMICS() SOLVE.C
INPUT TFINAL = 10, INTEGSTP = 0.1, X = 3 M\\nCODE DYNAMICS() SOLVE.C
U1' = U2\\nE = FR()\\nINPUT TFINAL = 10, INTEGSTP = 0.1, U1 = 30 DEG, U2 = 3\\nCODE ODE() SOLVE.C
U1' = U2\\nE = FR()\\nINPUT TFINAL = 10, INTEGSTP = 0.1, U1' = 30 DEG, U2 = 3 M\\nCODE ODE() SOLVE.C
E = FR()\\nINPUT TFINAL = 10, INTEGSTP = 0.1, U1 = 1, U1' = 3 DEG, U2' = 4\\nCODE ODE() SOLVE.C
E = T\\nOUTPUT T SEC, X M, X [1], X[2] M, U1 M, NOPE M, X (Y)\\nINPUT TFINAL = 10, INTEGSTP = 0.1\\nCODE DYNAMICS() SOLVE.C
E = [X]\\nOUTPUT E [1], E [NO], X\\nINPUT TFINAL = 10, INTEGSTP = 0.1\\nCODE DYNAMICS() SOLVE.C
E = [X]\\nOUTPUT E [1], E [2, 3], E [12]\\nINPUT TFINAL = 10, INTEGSTP = 0.1\\nCODE DYNAMICS() SOLVE.C
INPUT TFINAL = 10, INTEGSTP = 0.1\\nCODE DYNAMICS() A.C\\nCODE ODE() B.C
CODE NOPE() SOLVE.C
CODE DYNAMICS()[X X=1, Y Y=, 3] SOLVE.C
"""

BROKEN = """\

%
% only a comment
%x\\n
A
A B
A = 
= 3
A = )
A = (
A = (3
A = 3)
A == 3
A = 3 4
A = 3 = 4
A = 3 +
A = * 3
A = X^
A = -
A = [
A = [1, 2
A = [1,, 2]
A = [;]
A = [1; ]
A = []
A[1
A[] = 3
A[1] 3
A[1,] = 3
A> = 
A> 3
A>> = 0>>
A = 'x'
A = "x"
A = X.Y
A = #3
A = 3 $ 4 @
A \\\\ B
A = 1..2
A = .
A = 1E3
A = 1.5e3
A = 1.5E
A = \u00e9
\u00e9 = 3
CONSTANTS
CONSTANTS ,
CONSTANTS A,
CONSTANTS A B
CONSTANTS A{
CONSTANTS A{}
CONSTANTS A{1
CONSTANTS A{1:}
CONSTANTS A{1,}
CONSTANTS A{:2}
CONSTANTS A{X}
CONSTANTS A{1:2:3}
CONSTANTS 3
CONSTANTS A =
CONSTANTS A++
CONSTANTS + A
CONSTANTS A{2}{3}
CONSTANTS A{2,2}{3}
CONSTANTS A = 3 B
VARIABLES
VARIABLES '
VARIABLES X '
VARIABLES X{2}'''
VARIABLES X{
VARIABLES X{} 
VARIABLES = 3
VARIABLES CONSTANTS X
MOTIONVARIABLES'
FRAMES
FRAMES A{
FRAMES A{X}
FRAMES A{1,}
FRAMES A{1:}
FRAMES ,A
FRAMES A,,B
FRAMES A FRAMES B
FRAMES A{2} = 3
NEWTONIAN
NEWTONIAN 3
BODIES A{1:
PARTICLES A = B, C
IMAGINARY
MASS
MASS A
MASS A =
MASS = 3
MASS 3 = 3
MASS A = 3,
MASS()
MASS(
PARTICLES A\\nMASS A = B = 
PARTICLES A\\nMASS A = = B
INERTIA
INERTIA A
INERTIA A,
INERTIA A(,1
INERTIA A(B, 1
INERTIA A(B), 
INERTIA(A
BODIES A\\nINERTIA A, , 2
BODIES A\\nINERTIA A(A) 1, 2
INPUT
INPUT X
INPUT X =
INPUT X = 3,
INPUT = 3
INPUT X = 3 4 5
INPUT X = 3 = 4
INPUTS X = 3
OUTPUT
OUTPUT ,
OUTPUT X,
CODE
CODE DYNAMICS
CODE DYNAMICS()
CODE DYNAMICS() X
CODE DYNAMICS() X.
CODE DYNAMICS( X.Y
CODE () X.Y
CODE ALGEBRAIC(,) X.Y
SAVE
SAVE X
SAVE X.
ENCODE
ENCODE ,
UNITSYSTEM
FRAMES A\\nEXPRESS(A1>, A
FRAMES A\\nEXPRESS(A1> A)
FRAMES A\\nEXPRESS(, A)
FRAMES A\\nX> = EXPRESS(A1>,)
FRAMES A\\nX> = A1> +
FRAMES A\\nX> = A1> A2>
FRAMES A\\nX> = + A1>
F(
F()
F(,)
F)
X = F(
X = F(,)
X = COS(3
X = COS 3
X = COS(3,
X = MAX(3,
X = COLS([1,2],1,2,
CONSTANTS X\\n(X) = 3
CONSTANTS X\\nX' = 3
CONSTANTS X\\nX'' + 3 = 3
CONSTANTS X\\nX = 3\\n\\n)\\n\\nX = 4
CONSTANTS X\\n]\\nCONSTANTS Y
CONSTANTS X &\\n, Y
CONSTANTS X %, Y\\n, Z % no line end
CONSTANTS X\\r\\nX = 3\\r\\n
CONSTANTS X\\tY
0>
1>>
0> = 3
1.5
3
""".split("\n")

ATOMS = ["X", "Y", "Z", "Y'", "Z''", "U1", "U2", "W", "G", "L", "M1", "K", "F", "T", "PI", "NOPE",
         "3", "2.5", "1.5E-3", "E", "E2", "A", "P", "O", "A_B", "C_A", "U1'", "x", "y"]
VECTORS_ = ["A1>", "B2>", "C3>", "N1>", "0>", "1>>", "P_O_P>", "V_P_N>", "W_A_N>", "A_O_N>",
            "ALF_C_N>", "I_C_O>>", "I_P_O>>", "E>", "W_B_A>", "P_P_Q>"]
NAMES = ["N", "A", "B", "C", "D", "P", "Q", "O", "S", "CO", "NOPE"]
FUNCTIONS = {
    1: ["EXPAND", "DT", "EXPLICIT", "TRANSPOSE", "INV", "EIG", "COS", "SQRT", "CEIL", "SQR",
        "LOG10", "ABS", "DET", "COLS", "ROWS", "MAG", "RHS", "UNITVEC", "ROOTS", "ROUND"],
    2: ["FACTOR", "D", "DOT", "CROSS", "COEF", "EXCLUDE", "INCLUDE", "ATAN2", "MAX", "MIN",
        "COLS", "ROWS", "ROOTS", "POLYNOMIAL", "DIAGMAT"],
    3: ["ARRANGE", "ELEMENT", "DIAGMAT", "MAX", "ROWS"],
}


def expression(depth=0):
    r = R.random()
    if depth > 2 or r < 0.35:
        return R.choice(ATOMS if R.random() < 0.7 else VECTORS_)
    e = expression(depth + 1)
    if r < 0.6:
        return e + R.choice(["+", "-", "*", "/", "^", " + ", "*"]) + expression(depth + 1)
    if r < 0.65:
        return f"({e})"
    if r < 0.7:
        return f"-{e}"
    if r < 0.77:
        rows = R.randint(1, 2)
        cols = R.randint(1, 3)
        return "[" + "; ".join(", ".join(expression(depth + 2) for _ in range(cols))
                               for _ in range(rows)) + "]"
    if r < 0.8:
        return f"{R.choice(['E', 'X', 'E2'])}[{R.randint(1, 3)}{R.choice(['', ',2', ',X'])}]"
    if r < 0.93:
        n = R.choice([1, 1, 2, 3])
        args = [e] + [expression(depth + 2) for _ in range(n - 1)]
        return f"{R.choice(FUNCTIONS[n])}({', '.join(args)})"
    name = R.choice(NAMES)
    return R.choice([
        f"EXPRESS({e}, {name})", f"DT({e}, {name})", f"D({e}, X, {name})", f"MATRIX({name}, {e})",
        f"VECTOR({name}, {e})", f"CM({name})", f"CM(O, {name})", f"MASS({name})", "MASS()",
        f"EVALUATE({e}, X=3, Y=G)", f"REPLACE({e}, X={expression(2)})", "FR() + FRSTAR()",
        f"TAYLOR({e}, 0:2, X=0)", f"EXPRESS(INERTIA({name}), A)", "PARTIALS(V_P_N>, U1)"])


def statement():
    a, b, c, d = (R.choice(NAMES) for _ in range(4))
    e = expression()
    new = R.choice(["E", "E2", "X", "Y", "U1'", "U2'", "W'", "Y'", "A_B", f"{a}_{b}", "F", "Z"])
    vec = R.choice(["E>", f"P_{a}_{b}>", f"V_{a}_{b}>", f"A_{a}_{b}>", f"W_{a}_{b}>",
                    f"ALF_{a}_{b}>", f"FORCE_{a}>", f"TORQUE_{a}>", f"I_{a}_{b}>>", "V_1_2_3>"])
    return R.choice([
        f"{new} = {e}", f"{new} = {e}", f"{vec} = {e}", f"{vec} = {e}",
        f"{new} {R.choice([':=', '+=', '^='])} {e}", f"E[{R.randint(1, 2)}] = {e}",
        f"E[1,{R.choice('12X')}] = {e}",
        f"SIMPROT({a}, {b}, {R.randint(-3, 3)}, {e})", f"ANGVEL({a}, {b})",
        f"{R.choice(['V2PTS', 'A2PTS', 'A1PT'])}({a}, {b}, {c}, {d})",
        f"FORCE({a}/{b}, {e})", f"FORCE({a}, {e})", f"GRAVITY({e})", f"MASS {a} = {e}",
        f"INERTIA {R.choice('CD')}{R.choice(['', '_O(A)', '_S(B)'])}, {e}, X, 3",
        f"{R.choice(['EXPAND', 'EXPLICIT', 'SOLVE'])}({e})", f"EXPRESS({e}, {a})",
        f"FACTOR({new}, {e})", f"ARRANGE({new}, 2, X)", f"SOLVE({e}, X, Y)",
        f"EIG({e}, E, E2)", "KANE()", f"INPUT {new} = {e}, X = 3 DEG",
        f"OUTPUT X M, {new} {e}", f"CODE {R.choice(['ALGEBRAIC', 'NONLINEAR'])}({e}, X) A.B",
        "INPUT TFINAL = 3, INTEGSTP = 0.1\nCODE DYNAMICS() A.B",
        f"DEGREES {R.choice(['ON', 'OFF'])}", "CONSTRAIN(DEPENDENT[U1])",
        f"VARIABLES {R.choice(['V', 'Q'])}{{{R.randint(0, 2)}}}{R.choice(['', chr(39)])}",
        f"{R.choice(['POINTS', 'FRAMES', 'PARTICLES', 'BODIES'])} {a}"])


TOKEN = re.compile(r"\s+|[A-Za-z]\w*|[\d.]+|.")


def damaged(text):
    tokens = TOKEN.findall(text)
    for _ in range(R.randint(1, 3)):
        i, j = R.randrange(len(tokens)), R.randrange(len(tokens))
        k = R.random()
        if k < 0.4:
            del tokens[i]
        elif k < 0.6:
            tokens.insert(i, tokens[i])
        elif k < 0.8:
            tokens[i], tokens[j] = tokens[j], tokens[i]
        else:
            tokens.insert(i, tokens[j])
        if not tokens:
            break
    return "".join(tokens)


def lines(text):
    return [line.replace("\\n", "\n") for line in text.splitlines()]


def main():
    examples = [p.read_text() for p in sorted(EXAMPLES.rglob("*.al"))]
    if not STRESS:
        for code in examples:
            add(code)
            add(code, True)
        for code in lines(DECLARATIONS):
            add(code)
        for code in lines(STATEMENTS):
            add(WORLD + code)
        for code in lines(CODES):
            add(WORLD + code, True)
            add(WORLD + code)
        for code in BROKEN:
            add(code.replace("\\n", "\n").replace("\\r", "\r").replace("\\t", "\t"))
        # a sum is as deep as it is long: RecursionError
        for n in (900, 1100, 5000):
            add("VARIABLES X\nE = " + "+".join(["X"] * n))
        add("VARIABLES X\nE = " + "(" * 200 + "X" + ")" * 200)
    for _ in range(int(250 * FACTOR)):
        add(WORLD + "\n".join(statement() for _ in range(R.randint(1, 4))), R.random() < 0.5)
    pieces = [WORLD + s for s in lines(STATEMENTS)] + lines(DECLARATIONS)
    for _ in range(int(120 * FACTOR)):
        add(damaged(R.choice(pieces)))
    for _ in range(int(20 * FACTOR)):
        # some lines of an example
        code = R.choice(examples).splitlines()
        i = R.randrange(len(code))
        add(damaged("\n".join(code[i:i + 12])), True)
    if STRESS:
        exprenc.DIFF = pathlib.Path(sys.argv[3])
    write("autolev", VECTORS, __doc__.split("\n")[0])


if __name__ == "__main__":
    main()
