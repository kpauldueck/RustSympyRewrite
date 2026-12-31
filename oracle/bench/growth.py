"""How the time of an operation grows with the size of the problem.

    ASK=target/release/examples/ask python oracle/bench/growth.py [PATTERN] [--sympy | --compare]

Each operation runs with sizes N, 2N and 4N. A step that doubles the size and
takes 8 times as long, or a memory that explodes, is worth a look: that is how
the ranks, the long sums and the nested functions were found. `--sympy` adds
SymPy's time for the largest size (40 s at most). An answer that is an error is
shown at the end of the line. `--compare` runs only the largest size on both
sides, each timing itself, compares the answers and lists them with those at
the top where rsympy wins least. PATTERN is a regular expression for the names.
"""
# ruff: noqa: E501, E702
import json
import math
import os
import re
import resource
import subprocess
import sys
import threading
import time

ASK = os.environ.get("ASK", "target/release/examples/ask")
SETUP = "from sympy import *\nx, y, z, t, p = symbols('x y z t p')\n"
# name: (N, what comes before, what is timed)
OPERATIONS = {
    "read a+b+..": (1000, "s=' + '.join('%d*x**%d*y**%d'%(i%7+2,i%50,i//50) for i in range(N))","sympify(s)"),
    "loop total+=": (1000, "v=symbols('v0:%d'%N)\ndef f():\n    s=0\n    for i,a in enumerate(v):\n        s+=i*a\n    return s","f()"),
    "loop product*=": (500, "v=symbols('v0:%d'%N)\ndef f():\n    s=1\n    for i,a in enumerate(v):\n        s*=a\n    return s","f()"),
    "read a*b*..": (500, "s='*'.join('v%d'%i for i in range(N))","sympify(s)"),
    "free_symbols": (2000, "v=symbols('v0:%d'%N); e=Add(*[sin(a) for a in v])","len(e.free_symbols)"),
    "diff long sum": (2000, "v=symbols('v0:%d'%N); e=Add(*[a*x**(i%9) for i,a in enumerate(v)])","diff(e,x)"),
    "subs dict": (500, "v=symbols('v0:%d'%N); e=Add(*[sin(a) for a in v]); d={a:a+1 for a in v}","e.subs(d)"),
    "subs numbers": (500, "v=symbols('v0:%d'%N); e=Add(*[sin(a*x) for a in v]); d={a:i for i,a in enumerate(v)}","e.subs(d)"),
    "evalf subs": (1000, "v=symbols('v0:%d'%N); e=Add(*[sin(a) for a in v]); d={a:0.5*i for i,a in enumerate(v)}","e.evalf(subs=d)"),
    "lambdify many": (500, "v=symbols('v0:%d'%N); e=Add(*[sin(a)*b for a,b in zip(v,v[1:])])","lambdify([v],e,'math')([0.5]*N)"),
    "cse": (200, "v=symbols('v0:%d'%N); e=[sin(a*b)+cos(a*b)*(a+b) for a,b in zip(v,v[1:])]","cse(e)"),
    "gradient": (100, "v=symbols('v0:%d'%N); e=sum(sin(a*b)*exp(b) for a,b in zip(v,v[1:]))","[diff(e,a) for a in v]"),
    "nested sin": (100, "e=x\nfor i in range(N):\n    e=sin(e)+x","diff(e,x)"),
    "Poly many gens": (20, "v=symbols('v0:%d'%N); e=sum(v)**2","Poly(e,*v)"),
    "Poly power": (50, "p=Poly(x+y+1,x,y)","p**N"),
    "matrix eye mul": (40, "A=Matrix(N,N,lambda i,j:i*j%7-3)","A*A"),
    "matrix inv int": (20, "A=Matrix(N,N,lambda i,j:(i*i+3*j*i+j*j*j)%101-50+(100 if i==j else 0))","A.inv()"),
    "matrix det int": (20, "A=Matrix(N,N,lambda i,j:(i*i+3*j*i+j*j*j)%101-50)","A.det()"),
    "matrix rank": (20, "A=Matrix(N,N,lambda i,j:(i*i+3*j*i+j*j*j)%101-50)","A.rank()"),
    "matrix charpoly": (10, "A=Matrix(N,N,lambda i,j:(i*i+3*j*i+j*j*j)%101-50)","A.charpoly()"),
    "matrix LU": (20, "A=Matrix(N,N,lambda i,j:(i*i+3*j*i+j*j*j)%101-50)","A.LUdecomposition()[0][N-1,N-1]"),
    "matrix QR": (4, "A=Matrix(N,N,lambda i,j:(i*i+3*j*i+j*j*j)%11-5)","A.QRdecomposition()"),
    "matrix float inv": (10, "A=Matrix(N,N,lambda i,j:((i*i+3*j*i+j*j*j)%101-50)/7.0)","A.inv()"),
    "matrix str": (40, "A=Matrix(N,N,lambda i,j:x**i+j)","str(A)"),
    "matrix symbolic mul": (10, "A=Matrix(N,N,lambda i,j:Symbol('a%d_%d'%(i,j)))","A*A.T"),
    "matrix subs": (30, "A=Matrix(N,N,lambda i,j:sin(x*i+j))","A.subs(x,y)"),
    "sparse mul": (200, "A=SparseMatrix(N,N,{(i,j):i+j+1 for i in range(N) for j in (i-1,i,i+1) if 0<=j<N})","A*A"),
    "solve linear": (20, "v=symbols('v0:%d'%N); eqs=[v[i]*4-(v[i-1] if i else 0)-(v[i+1] if i<N-1 else 0)-i for i in range(N)]","solve(eqs,v)"),
    "linsolve": (20, "v=symbols('v0:%d'%N); eqs=[v[i]*4-(v[i-1] if i else 0)-(v[i+1] if i<N-1 else 0)-i for i in range(N)]","linsolve(eqs,*v)"),
    "together": (10, "e=Add(*[1/(x+k) for k in range(N)])","together(e)"),
    "apart": (10, "e=1/Mul(*[(x+k) for k in range(N)])","apart(e)"),
    "cancel": (20, "e=(x**N-1)/(x-1)","cancel(e)"),
    "factor x^n-1": (50, "e=x**N-1","factor(e)"),
    "collect": (500, "v=symbols('v0:%d'%N); e=Add(*[a*x**(i%20) for i,a in enumerate(v)])","collect(e,x)"),
    "simplify sum": (20, "v=symbols('v0:%d'%N); e=Add(*[sin(a)**2+cos(a)**2 for a in v])","simplify(e)"),
    "trigsimp": (5, "v=symbols('v0:%d'%N); e=Add(*[sin(a)**2+cos(a)**2 for a in v])","trigsimp(e)"),
    "series exp": (10, "","series(exp(x)*cos(x),x,0,N)"),
    "piecewise": (10, "e=[Piecewise((x+i,x<i),(x-i,True)) for i in range(N)]","piecewise_fold(Add(*e[:6]))"),
    "Union": (50, "","Union(*[Interval(2*i,2*i+1) for i in range(N)])"),
    "FiniteSet": (1000, "","FiniteSet(*range(N))"),
    "And": (200, "v=symbols('v0:%d'%N)","And(*[Or(a,~b) for a,b in zip(v,v[1:])])"),
    "to_cnf": (4, "v=symbols('v0:%d'%(2*N))","to_cnf(Or(*[And(v[2*i],v[2*i+1]) for i in range(N)]))"),
    "latex mat": (30, "A=Matrix(N,N,lambda i,j:x**i/(j+1))","latex(A)"),
    "pretty sum": (200, "e=Add(*[x**i/(i+1) for i in range(N)])","pretty(e)"),
    "srepr": (1000, "e=Add(*[x**i/(i+1) for i in range(N)])","srepr(e)"),
    "ccode": (500, "e=Add(*[x**i/(i+1) for i in range(N)])","ccode(e)"),
    "sum of floats": (1000, "v=symbols('v0:%d'%N)","Add(*[0.1*i*a for i,a in enumerate(v)])"),
    "reading floats": (500, "s=' + '.join('0.%d*x**%d'%(i+1,i) for i in range(N))","sympify(s)"),
    "summation": (5, "n=symbols('n')","summation(z**N*z,(z,1,n))"),
    "lagrange interp": (10, "","interpolate([(i,i**3%17) for i in range(N)],x)"),
    "nsolve": (3, "v=symbols('v0:%d'%N)","nsolve([v[i]**2+v[i-1]-3 for i in range(N)],v,[1]*N)"),
    "dsolve sys": (2, "f=[Function('f%d'%i) for i in range(N)]","dsolve([f[i](t).diff(t)-sum(((i+j)%3)*f[j](t) for j in range(N)) for i in range(N)])"),
    "tensor kron": (2, "from sympy.physics.quantum import TensorProduct\nA=Matrix(2,2,[1,x,y,2])","TensorProduct(*[A]*N)"),
    "primes": (20000, "","len(list(primerange(N)))"),
    "rational sum": (500, "","sum(Rational(1,k) for k in range(1,N))"),
    "array": (20, "","Array([[x**i*j for i in range(N)] for j in range(N)]).tolist()[-1][-1]"),
    "permgroup": (6, "from sympy.combinatorics.named_groups import SymmetricGroup","SymmetricGroup(N).order()"),
    "jacobian": (10, "v=symbols('v0:%d'%N); F=Matrix([sin(a*b)*exp(c) for a,b,c in zip(v,v[1:]+v[:1],v[2:]+v[:2])])","F.jacobian(v)"),
    "hessian": (10, "v=symbols('v0:%d'%N); f=sum(a*b*sin(c) for a,b,c in zip(v,v[1:],v[2:]))","hessian(f,v)"),
    "cse of jac": (10, "v=symbols('v0:%d'%N); F=Matrix([sin(a*b)*exp(c)+sum(v)**2 for a,b,c in zip(v,v[1:]+v[:1],v[2:]+v[:2])]); J=F.jacobian(v)","cse(J)"),
    "subs jac": (10, "v=symbols('v0:%d'%N); F=Matrix([sin(a*b)*exp(c) for a,b,c in zip(v,v[1:]+v[:1],v[2:]+v[:2])]); J=F.jacobian(v)","J.subs({a:i*0.5 for i,a in enumerate(v)})"),
    "lambdify jac": (10, "v=symbols('v0:%d'%N); F=Matrix([sin(a*b)*exp(c) for a,b,c in zip(v,v[1:]+v[:1],v[2:]+v[:2])]); J=F.jacobian(v); f=lambdify([v],J)","f([0.5]*N)"),
    "ccode big": (100, "v=symbols('v0:%d'%N); e=Add(*[sin(a*b)*exp(b)/(1+a**2) for a,b in zip(v,v[1:])])","ccode(e)"),
    "xreplace many": (500, "v=symbols('v0:%d'%N); e=Add(*[sin(a) for a in v]); d={a:a+1 for a in v}","e.xreplace(d)"),
    "count_ops": (1000, "v=symbols('v0:%d'%N); e=Add(*[sin(a*x)**2 for a in v])","count_ops(e)"),
    "expand sq": (20, "v=symbols('v0:%d'%N); e=Add(*v)**2","expand(e)"),
    "expand cube": (10, "v=symbols('v0:%d'%N); e=Add(*v)**3","expand(e)"),
    "expand x": (50, "","expand((x+y+1)**N)"),
    "factor multi": (3, "e=expand((x+y+1)**N*(x-y+2)**N*(x*y+3))","factor(e)"),
    "Poly mul": (50, "p=Poly((x+y+1)**(N//5),x,y)","p*p"),
    "resultant": (3, "a=Add(*[(i+y)*x**i for i in range(N+1)]); b=Add(*[(i*y-1)*x**i for i in range(N+1)])","resultant(a,b,x)"),
    "solve_poly_sys": (1, "","solve_poly_system([x**2+y**2-N, x*y-1],x,y)"),
    "eigen sym": (2, "A=Matrix(N,N,lambda i,j: 1 if abs(i-j)==1 else 0)","A.eigenvals()"),
    "sym det": (3, "A=Matrix(N,N,lambda i,j:Symbol('a%d_%d'%(i,j)))","A.det()"),
    "sym inv": (2, "A=Matrix(N,N,lambda i,j:Symbol('a%d_%d'%(i,j)))","A.inv()"),
    "sym LUsolve": (2, "A=Matrix(N,N,lambda i,j:Symbol('a%d_%d'%(i,j)));b=Matrix(N,1,symbols('b0:%d'%N))","A.LUsolve(b)"),
    "mat pow": (20, "A=Matrix(N,N,lambda i,j:(i*j+1)%7)","A**10"),
    "mat exp": (2, "A=Matrix(N,N,lambda i,j:1 if j==i+1 else 0)","(A*t).exp()"),
    "float matmul": (20, "A=Matrix(N,N,lambda i,j:0.1*i+j)","A*A"),
    "float LUsolve": (10, "A=Matrix(N,N,lambda i,j:1.0/(i+j+1)+(i==j)*1.0 if i!=j else 5.0);b=ones(N,1)","A.LUsolve(b)"),
    "float eig": (3, "A=Matrix(N,N,lambda i,j:1.0/(i+j+1))","A.eigenvals()"),
    "evalf sum terms": (1000, "e=Add(*[sqrt(k) for k in primerange(N*8)])","e.evalf(30)"),
    "evalf pi": (5000, "","pi.evalf(N)"),
    "evalf exp hi": (2000, "","exp(sqrt(2)).evalf(N)"),
    "evalf zeta": (50, "","zeta(3).evalf(N)"),
    "evalf bessel": (50, "","besselj(1,Rational(5,2)).evalf(N)"),
    "Sum evalf": (50, "n=symbols('n')","Sum(1/n**2,(n,1,oo)).evalf(N)"),
    "float str": (500, "v=[Float(k)/7 for k in range(N)]","str(v)"),
    "rational nsimplify": (5, "","[nsimplify(0.1*k) for k in range(N)]"),
    "series multi": (5, "","series(sin(x*y)*exp(x)/(1+x),x,0,N)"),
    "rsolve": (1, "n=symbols('n',integer=True);f=Function('f')","rsolve(f(n+2)-f(n+1)-N*f(n),f(n))"),
    "ode series": (4, "f=Function('f')","dsolve(f(x).diff(x,2)+x*f(x),f(x),hint='2nd_power_series_ordinary',n=N)"),
    "integrate terms": (20, "e=Add(*[k*x**k*exp(x) for k in range(1,N//4)])","integrate(e,x)"),
    "integrate rat": (2, "e=1/(x**N+1)","integrate(e,x)"),
    "diff high": (5, "","diff(exp(x**2)*sin(x),x,N)"),
    "fcode": (200, "v=symbols('v0:%d'%N); e=Add(*[a*b for a,b in zip(v,v[1:])])","fcode(e)"),
    "pickle": (500, "import pickle\nv=symbols('v0:%d'%N); e=Add(*[sin(a*x) for a in v])","len(pickle.dumps(e))"),
    "eq big": (500, "v=symbols('v0:%d'%N); e=Add(*[sin(a*x) for a in v]); f=Add(*[sin(a*x) for a in reversed(v)])","e==f"),
    "sort big": (500, "v=symbols('v0:%d'%N); e=[a*b**2+sin(a) for a,b in zip(v,v[1:])]","sorted(e,key=default_sort_key)[0]"),
    "ordered": (500, "v=symbols('v0:%d'%N); e=[a*b**2+sin(a) for a,b in zip(v,v[1:])]","list(ordered(e))[0]"),
    "symbols": (2000, "","symbols('q0:%d'%N)[-1]"),
    "dict of exprs": (2000, "d={x**i+y:i for i in range(N)}","sum(d[x**i+y] for i in range(N))"),
    "sets inter": (20, "","Intersection(Union(*[Interval(3*i,3*i+2) for i in range(N)]),Union(*[Interval(3*i+1,3*i+3) for i in range(N)]))"),
    "solveset ineq": (3, "","reduce_inequalities([Mul(*[x-i for i in range(N)])>0],x)"),
    "quantum": (4, "from sympy.physics.secondquant import *\ni=symbols('i0:%d'%N,below_fermi=True)","wicks(Mul(*[Fd(a)*F(b) for a,b in zip(i,reversed(i))])).doit() if N<9 else 0"),
    "mechanics": (1, "from sympy.physics.mechanics import *\nq=dynamicsymbols('q0:%d'%N)\nfrom sympy.physics.mechanics import *\nT=sum(cos(a-b)*a.diff(t)*b.diff(t) for a in q for b in q)","LagrangesMethod(T-sum(cos(a) for a in q),q).form_lagranges_equations()"),
    "rot chain": (3, "q=symbols('q0:%d'%N);R=eye(3)\nfor a in q:\n    R=R*Matrix([[cos(a),-sin(a),0],[sin(a),cos(a),0],[0,0,1]])","R[0,0]"),
    "stats": (5, "from sympy.stats import *\nX=[Die('X%d'%i,6) for i in range(N//5+1)]","E(sum(X))"),
    "np vector f": (20000, "import numpy as np\nf=lambdify(x,sin(x)*exp(-x**2)+x**3/(1+x**2),'numpy'); a=np.linspace(0,1,N)","float(f(a).sum())"),
    "np 2d": (50, "import numpy as np\nf=lambdify((x,y),sin(x*y)+x**2,'numpy'); a,b=np.meshgrid(np.linspace(0,1,N),np.linspace(0,1,N))","float(f(a,b).sum())"),
    "math f loop": (2000, "f=lambdify(x,sin(x)*exp(-x**2)+x**3/(1+x**2),'math')","sum(f(i*0.001) for i in range(N))"),
    "mp f loop": (200, "f=lambdify(x,sin(x)*exp(-x**2)+x**3/(1+x**2),'mpmath')","sum(f(i*0.001) for i in range(N))"),
    "evalf loop": (200, "e=sin(x)*exp(-x**2)+x**3/(1+x**2)","sum(e.evalf(subs={x:i*0.001}) for i in range(N))"),
    "subs loop": (200, "e=sin(x)*exp(-x**2)+x**3/(1+x**2)","[e.subs(x,i*0.001).evalf() for i in range(N)][-1]"),
    "euler step": (500, "def g(y,t): return -y+t","__import__('functools').reduce(lambda y,i:y+0.01*(-y+i*0.01),range(N),1.0)"),
    "np matmul": (50, "import numpy as np\na=np.arange(N*N).reshape(N,N)/7.0","float((a@a).sum())"),
    "np solve": (20, "import numpy as np\na=np.eye(N)*N+np.ones((N,N))","float(np.linalg.solve(a,np.ones(N)).sum())"),
    "poly ring": (5, "from sympy.polys.rings import ring\nR,a,b,c=ring('a,b,c',QQ); p=(a+b+c+1)**N","len(p*p)"),
    "DM mul": (30, "from sympy.polys.matrices import DomainMatrix\nA=DomainMatrix([[ZZ(i*j%7) for i in range(N)] for j in range(N)],(N,N),ZZ)","(A*A).shape"),
    "DM poly det": (3, "A=Matrix(N,N,lambda i,j:x**i+j*y+i*j)","factor(A.det())"),
    "dense jac num": (10, "v=symbols('v0:%d'%N); e=Matrix([a**2+sin(b) for a,b in zip(v,v[1:])]); f=lambdify(v,e.jacobian(v),'sympy')","[f(*[0.1*k]*N) for k in range(50)][-1]"),
    "laplace": (1, "s=symbols('s')","laplace_transform(Add(*[t**k*exp(-k*t)*sin(t) for k in range(N)]),t,s,noconds=True)"),
    "inv laplace": (1, "s=symbols('s')","inverse_laplace_transform(Mul(*[1/(s+k) for k in range(1,N+1)]),s,t)"),
    "fourier ser": (2, "","fourier_series(x**2,(x,-pi,pi)).truncate(N)"),
    "summation sym": (1, "n,k=symbols('n k',integer=True)","summation(k**N,(k,1,n))"),
    "limit": (1, "","limit((exp(x)-Add(*[x**k/factorial(k) for k in range(N+1)]))/x**(N+1),x,0)"),
    "nroots": (10, "","Poly(x**N+3*x**2-1,x).nroots()"),
    "real_roots": (5, "","Poly(Mul(*[x**2-k for k in range(1,N)])+1,x).real_roots()"),
    "integer factor": (1, "","factorint(2**(N*29)-1)"),
    "diophantine": (1, "","diophantine(x**2-13*y**2-N)"),
    "partitions": (200, "","npartitions(N)"),
    "plagrange": (5, "","legendre(N,x)"),
    "wigner": (2, "from sympy.physics.wigner import *","wigner_3j(N,N,N,0,0,0)"),
    "clebsch": (2, "from sympy.physics.wigner import *","gaunt(N,N,N,0,0,0)"),
    "hydrogen": (2, "from sympy.physics.hydrogen import *\nr=symbols('r',positive=True)","integrate(R_nl(N,0,r)**2*r**2,(r,0,oo))"),
    "units": (1, "from sympy.physics.units import *","convert_to(N*kilometer/hour,meter/second)"),
    "codegen": (20, "from sympy.utilities.codegen import codegen\nv=symbols('v0:%d'%N); e=Add(*[sin(a)*b for a,b in zip(v,v[1:])])","len(codegen(('f',e),'C99')[0][1])"),
    "tensor": (2, "","tensorproduct(Array(range(N)),Array(range(N)),Array(range(N))).shape"),
    "derive array": (4, "v=symbols('v0:%d'%N)","derive_by_array(derive_by_array(sin(Add(*v)),v),v).shape"),
    "christoffel": (1, "from sympy.diffgeom import *\nfrom sympy.diffgeom.rn import R2_p,R2\nTP=TensorProduct","metric_to_Riemann_components(R2.r**2*TP(R2.dtheta,R2.dtheta)+TP(R2.dr,R2.dr)).shape"),
    "likelihood": (50, "mu,s=symbols('mu s',positive=True); d=[Rational(k*7%13,3) for k in range(N)]; L=S(1)\nfor k in d:\n    L=L*exp(-(k-mu)**2/(2*s**2))/sqrt(2*pi*s**2)", "solve(diff(expand_log(log(L),force=True),mu),mu)"),
    "likelihood prod": (50, "mu,s=symbols('mu s',positive=True); d=[Rational(k*7%13,3) for k in range(N)]", "prod([exp(-(k-mu)**2/(2*s**2))/sqrt(2*pi*s**2) for k in d])"),
    "least squares": (50, "a,b,c=symbols('a b c')", "solve([diff(sum((a*k**2+b*k+c-Rational(k**3%11,2))**2 for k in range(N)),v) for v in (a,b,c)],[a,b,c])"),
    "lsq float": (50, "a,b,c=symbols('a b c')", "solve([diff(sum((a*k**2+b*k+c-0.1*(k**3%11))**2 for k in range(N)),v) for v in (a,b,c)],[a,b,c])"),
    "finite diff matrix": (10, "h=symbols('h');u=symbols('u0:%d'%N)", "Matrix(N,N,lambda i,j:(-2 if i==j else 1 if abs(i-j)==1 else 0)/h**2)*Matrix(u)"),
    "fem assembly": (10, "L,E=symbols('L E');K=zeros(N+1,N+1)\nfor e in range(N):\n    K[e:e+2,e:e+2]+=E/L*Matrix([[1,-1],[-1,1]])", "K[1:,1:].LUsolve(Matrix([0]*(N-1)+[1]))"),
    "markov chain": (5, "p,q=symbols('p q');P=Matrix(N,N,lambda i,j:p if j==(i+1)%N else q if j==(i-1)%N else 1-p-q if i==j else 0)", "(P**4)[0,0].expand()"),
    "stationary": (3, "P=Matrix(N,N,lambda i,j:Rational(1+(i*j)%3,sum(1+(i*k)%3 for k in range(N))))", "(P.T-eye(N)).nullspace()"),
    "transfer fn": (3, "s=symbols('s');A=Matrix(N,N,lambda i,j:1 if j==i+1 else -(j+1) if i==N-1 else 0)", "simplify(((s*eye(N)-A).inv()[0,N-1]))"),
    "char ode sys": (1, "x_=[Function('x%d'%i)(t) for i in range(N)]", "dsolve([x_[i].diff(t)+x_[i]*(i+1)-(x_[i-1] if i else 0) for i in range(N)])"),
    "taylor multi": (3, "", "expand(series(exp(sin(x)),x,0,N*2).removeO()**2)"),
    "perturbation": (3, "e=symbols('e');c=symbols('c0:%d'%(N+1))", "[Poly(expand((sum(c[i]*e**i for i in range(N+1)))**3+sum(c[i]*e**i for i in range(N+1))-1),e).coeff_monomial(e**k) for k in range(N)]"),
    "gauss integral": (1, "a=symbols('a',positive=True)", "integrate(x**(2*N)*exp(-a*x**2),(x,-oo,oo))"),
    "fourier coeffs": (5, "n=symbols('n')", "[integrate(x*sin(k*x),(x,-pi,pi)) for k in range(1,N)]"),
    "moments": (2, "from sympy.stats import *\nX=Normal('X',0,1)", "E(X**(2*N))"),
    "chem balance": (5, "A=Matrix(N,N+1,lambda i,j:(i*i+3*j+i*j)%5)", "A.nullspace()"),
    "jacobi quant": (3, "q=symbols('q0:%d'%N);r=sqrt(sum(a**2 for a in q))", "[[simplify(diff(1/r,a,b)) for a in q] for b in q]"),
    "laplacian r": (3, "q=symbols('q0:%d'%N);r=sqrt(sum(a**2 for a in q))", "simplify(sum(diff(r**(2-N),a,2) for a in q))"),
    "subs system": (10, "v=symbols('v0:%d'%N)\ne=v[0]\nfor i in range(1,N):\n    e=e.subs(v[i-1],sin(v[i])+i)", "e"),
    "nested frac": (10, "e=x\nfor i in range(N):\n    e=1/(i+1+e)", "cancel(e)"),
    "count graph": (10, "from sympy.combinatorics import *", "PermutationGroup([Permutation(list(range(1,N))+[0]),Permutation([1,0]+list(range(2,N)))]).order()"),
    "piecewise int": (3, "e=Piecewise(*[(x**k,x<k) for k in range(1,N+1)],(0,True))", "integrate(e,(x,0,N))"),
    "interpolating spline": (3, "", "interpolating_spline(3,x,list(range(N+1)),[k**3%7 for k in range(N+1)])"),
    "bspline": (5, "", "bspline_basis_set(3,list(range(N+4)),x)[0]"),
    "sum hyper": (1, "n,k=symbols('n k')", "summation(binomial(n,k)*x**k,(k,0,n))"),
    "simplify big trig": (3, "", "simplify(expand((sin(x)+cos(x))**N))"),
    "trig exp": (3, "", "expand(cos(x*N),trig=True)"),
    "radsimp": (2, "", "radsimp(1/Add(*[sqrt(p) for p in list(primerange(30))[:N]]))"),
    "nsolve big": (5, "v=symbols('v0:%d'%N);F=[4*v[i]-v[i-1]+v[i]**3/10-1 for i in range(N)]", "nsolve(F,v,[0]*N)"),
    "factor many vars": (10, "v=symbols('v0:%d'%N)", "factor(sum(a**2 for a in v))"),
    "factor many vars2": (5, "v=symbols('v0:%d'%N)", "factor(expand((v[0]+v[-1])*(sum(a**2 for a in v)+1)))"),
    "simplify quad form": (5, "v=symbols('v0:%d'%N)", "simplify(sum(a*b for a in v for b in v)/sum(a for a in v))"),
    "cancel many": (5, "v=symbols('v0:%d'%N)", "cancel(expand((v[0]+1)*sum(a**2 for a in v))/expand((v[0]+1)*(v[1]-2)))"),
    "together many": (5, "v=symbols('v0:%d'%N)", "together(sum(1/a for a in v))"),
    "factor frac many": (4, "v=symbols('v0:%d'%N)", "factor(sum(1/a for a in v))"),
    "simplify kin energy": (4, "m=symbols('m0:%d'%N);q=[Function('q%d'%i)(t) for i in range(N)]", "simplify(sum(m[i]*(q[i].diff(t)**2)*(sin(q[i])**2+cos(q[i])**2)/2 for i in range(N)))"),
    "solve lin letters": (3, "v=symbols('v0:%d'%N);c=symbols('c0:%d'%N)", "solve([v[i]+c[i]*v[(i+1)%N]-1 for i in range(N)],v)"),
    "solve lin sparse": (10, "v=symbols('v0:%d'%N)", "solve([2*v[i]-(v[i-1] if i else 0)-(v[i+1] if i<N-1 else 0)-1 for i in range(N)],v)"),
    "linsolve letters": (3, "v=symbols('v0:%d'%N);c=symbols('c0:%d'%N)", "linsolve([v[i]+c[i]*v[(i+1)%N]-1 for i in range(N)],v)"),
    "sqf many": (5, "v=symbols('v0:%d'%N)", "sqf_list(sum(a**2 for a in v)**2)"),
    "poly many mul": (10, "v=symbols('v0:%d'%N)", "Poly(sum(v),*v)**2"),
    "poly many eval": (10, "v=symbols('v0:%d'%N);p=Poly(sum(v)**2,*v)", "p.eval({a:1 for a in v})"),
    "poly many diff": (10, "v=symbols('v0:%d'%N);p=Poly(sum(a**2 for a in v),*v)", "[p.diff(a) for a in v]"),
    "poly many create": (20, "v=symbols('v0:%d'%N)", "Poly(sum(a*b for a,b in zip(v,v[1:])))"),
    "ring many": (20, "", "ring(symbols('v0:%d'%N),QQ)[0]"),
    "gcd many": (5, "v=symbols('v0:%d'%N)", "gcd(expand(sum(v)*(v[0]-1)),expand(sum(v)*(v[1]+1)))"),
    "minpoly": (1, "", "minimal_polynomial(sum(sqrt(p) for p in [2,3,5,7][:N]),x)"),
    "apart big": (4, "", "apart(1/prod(x-k for k in range(N)),x)"),
    "symmetrize": (2, "v=symbols('v0:%d'%N)", "symmetrize(sum(a**3 for a in v),*v)"),
    "lagrangian": (1, "q=[Function('q%d'%i)(t) for i in range(N)];X=[sum(sin(a) for a in q[:i+1]) for i in range(N)];Y=[sum(cos(a) for a in q[:i+1]) for i in range(N)]", "[simplify(expand(sum(a.diff(t)**2+b.diff(t)**2 for a,b in zip(X,Y))).diff(k.diff(t)).diff(t)) for k in q]"),
    "three link energy": (1, "q=[Function('q%d'%i)(t) for i in range(N)];X=[sum(sin(a) for a in q[:i+1]) for i in range(N)];Y=[sum(cos(a) for a in q[:i+1]) for i in range(N)]", "[simplify(expand(sum(a.diff(t)**2+b.diff(t)**2 for a,b in zip(X,Y))).diff(k.diff(t)).diff(t)) for k in q]"),
    "mass matrix solve": (1, "q=[Function('q%d'%i)(t) for i in range(N)];M=Matrix(N,N,lambda i,j:(N-max(i,j))*cos(q[i]-q[j]))", "M.LUsolve(Matrix(q))"),
    "mass matrix simp": (1, "q=symbols('q0:%d'%N);M=Matrix(N,N,lambda i,j:(N-max(i,j))*cos(q[i]-q[j]))", "M.det().simplify()"),
    "cse jac": (4, "v=symbols('v0:%d'%N);F=Matrix([sin(a*b)*exp(a-b) for a,b in zip(v,v[1:]+v[:1])])", "cse(F.jacobian(v))"),
    "codegen C": (20, "v=symbols('v0:%d'%N);e=sum(sin(a)*cos(b)**2 for a,b in zip(v,v[1:]))", "ccode(e)"),
    "pycode": (20, "v=symbols('v0:%d'%N);e=sum(sin(a)*cos(b)**2 for a,b in zip(v,v[1:]))", "pycode(e)"),
    "latex big": (20, "v=symbols('v0:%d'%N);e=sum(sin(a)*cos(b)**2/a for a,b in zip(v,v[1:]))", "latex(e)"),
    "srepr big": (20, "v=symbols('v0:%d'%N);e=sum(sin(a)*cos(b)**2/a for a,b in zip(v,v[1:]))", "srepr(e)"),
    "evalf big": (20, "v=symbols('v0:%d'%N);e=sum(sin(a)*cos(b)**2 for a,b in zip(v,v[1:])).subs({a:Rational(1,i+2) for i,a in enumerate(v)})", "e.evalf(30)"),
    "series big": (2, "", "series(exp(sin(x))*log(1+x)/cos(x),x,0,4*N)"),
    "series 2": (2, "", "series(tan(x)*sqrt(1+x),x,0,5*N)"),
    "gate sim": (2, "from sympy.physics.quantum import *\nfrom sympy.physics.quantum.qubit import *\nfrom sympy.physics.quantum.gate import *\nfrom sympy.physics.quantum.qft import QFT", "qapply(QFT(0,N).decompose()*Qubit('1'*N))"),
    "gaunt": (3, "from sympy.physics.wigner import *", "gaunt(N,N,2,1,-1,0)"),
    "tensor canon": (2, "from sympy.tensor.tensor import *\nL=TensorIndexType('L');ix=tensor_indices('i0:%d'%(2*N),L);A=TensorHead('A',[L]*2,TensorSymmetry.fully_symmetric(-2))", "prod([A(ix[2*i],-ix[(2*i+3)%(2*N)]) for i in range(N)]).canon_bp()"),
    "logic sat": (5, "v=symbols('v0:%d'%N)", "satisfiable(And(*[Or(a,~b,c) for a,b,c in zip(v,v[1:],v[2:])]))"),
    "simplify_logic": (2, "v=symbols('v0:%d'%N)", "simplify_logic(Xor(*v))"),
    "tridiag inv": (4, "a,b=symbols('a b');A=Matrix(N,N,lambda i,j:a if i==j else b if abs(i-j)==1 else 0)", "A.inv()"),
    "tridiag det letters": (5, "v=symbols('v0:%d'%N);A=Matrix(N,N,lambda i,j:v[i] if i==j else 1 if abs(i-j)==1 else 0)", "A.det()"),
    "tridiag charpoly": (5, "a,b=symbols('a b');A=Matrix(N,N,lambda i,j:a if i==j else b if abs(i-j)==1 else 0)", "A.charpoly()"),
    "circuit solve": (5, "v=symbols('v0:%d'%N);r=symbols('r0:%d'%(N+1))", "solve([(v[i]-(v[i-1] if i else 1))/r[i]+(v[i]-(v[i+1] if i<N-1 else 0))/r[i+1] for i in range(N)],v)"),
    "circuit LUsolve": (4, "r=symbols('r0:%d'%(N+1));A=Matrix(N,N,lambda i,j:1/r[i]+1/r[i+1] if i==j else -1/r[max(i,j)] if abs(i-j)==1 else 0)", "A.LUsolve(Matrix([1/r[0]]+[0]*(N-1)))"),
    "eigenvals sym": (2, "a,b=symbols('a b');A=Matrix(N,N,lambda i,j:a if i==j else b)", "A.eigenvals()"),
    "eigenvects rat": (3, "A=Matrix(N,N,lambda i,j:min(i,j)+1 if i>=j else 0)", "A.eigenvects()"),
    "jordan": (3, "A=Matrix(N,N,lambda i,j:2 if i==j else 1 if j==i+1 else 0);P=Matrix(N,N,lambda i,j:1 if i>=j else 0);B=P*A*P.inv()", "B.jordan_form()"),
    "exp mat": (2, "A=Matrix(N,N,lambda i,j:t if j==i+1 else 0)", "A.exp()"),
    "exp mat2": (1, "A=Matrix(N+1,N+1,lambda i,j:(i+1)*t if j==i else t if j==i+1 else 0)", "A.exp()"),
    "mat pow sym": (3, "A=Matrix(N,N,lambda i,j:x if i==j else y if j==i+1 else 0)", "A**10"),
    "mat pow int": (5, "A=Matrix(N,N,lambda i,j:(i*j+1)%7)", "A**100"),
    "kronecker": (2, "A=Matrix(2,2,[x,1,y,2])", "kronecker_product(*[A]*N)"),
    "sparse solve": (20, "A=SparseMatrix(N,N,lambda i,j:4 if i==j else -1 if abs(i-j)==1 else 0)", "A.LUsolve(Matrix([1]*N))"),
    "sparse chol": (20, "A=SparseMatrix(N,N,lambda i,j:4 if i==j else -1 if abs(i-j)==1 else 0)", "A.LDLdecomposition()"),
    "poisson2d": (3, "n=N;A=SparseMatrix(n*n,n*n,lambda i,j:4 if i==j else -1 if (abs(i-j)==1 and i//n==j//n) or abs(i-j)==n else 0)", "A.solve(Matrix([1]*(n*n)))"),
    "gram-schmidt": (3, "L=[Matrix([(i*j+j*j)%7+(i==j) for j in range(N)]) for i in range(N)]", "GramSchmidt(L)"),
    "svd sym": (1, "A=Matrix(N+1,N,lambda i,j:i+j)", "A.singular_values()"),
    "pinv": (2, "A=Matrix(N+2,N,lambda i,j:(i*j+i)%5+1)", "A.pinv()"),
    "wronskian": (2, "", "wronskian([exp(k*x) for k in range(1,N+1)],x)"),
    "vandermonde det": (2, "v=symbols('v0:%d'%N)", "factor(Matrix(N,N,lambda i,j:v[i]**j).det())"),
    "ode linear n": (1, "f=Function('f')", "dsolve(f(x).diff(x,N)-f(x),f(x))"),
    "ode sys const": (1, "F=[Function('f%d'%i)(t) for i in range(N)]", "dsolve([Eq(F[i].diff(t),(i+1)*F[i]+(F[i+1] if i<N-1 else 0)) for i in range(N)],F)"),
    "nonlinear poly sys": (1, "v=symbols('v0:%d'%(N+1))", "solve([v[i]**2-v[(i+1)%len(v)]-i for i in range(len(v))][:2],v[:2])"),
    "rational cancel": (5, "", "cancel(sum(k/(x+k) for k in range(1,N+1)))"),
    "cancel letters": (2, "v=symbols('v0:%d'%N)", "cancel(sum(1/(x-a) for a in v))"),
    "ratsimp": (3, "v=symbols('v0:%d'%N)", "ratsimp(sum(1/(x-a) for a in v))"),
}


def ours(setup, code, limit=30):
    """Seconds, MB of memory of its own at most, and what went wrong."""
    steps = [["packages", "numpy"], ["import", "*"], ["run", SETUP + setup], ["run", f"_a = ({code})"]]
    env = dict(os.environ, RSYMPY_ASK_TIMES="steps", RSYMPY_ASK_LIMIT="100000", RUST_MIN_STACK="268435456")
    pipes = dict(stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    p = subprocess.Popen([ASK], text=True, env=env, **pipes)
    most = [0]

    def watch():
        try:
            while p.poll() is None:
                with open(f"/proc/{p.pid}/status") as f:
                    own = [int(line.split()[1]) for line in f if line.startswith("RssAnon")]
                most[0] = max(most[0], *own, 0) if own else most[0]
                time.sleep(0.01)
        except OSError:
            pass

    threading.Thread(target=watch, daemon=True).start()
    try:
        out, err = p.communicate(json.dumps(steps) + "\n", timeout=limit)
    except subprocess.TimeoutExpired:
        p.kill()
        p.communicate()
        return math.inf, most[0] >> 10, ""
    times = [int(line) / 1e9 for line in err.split() if line.isdigit()]
    failed = len(times) < 2 or "rror" in out or "orted" in out
    return times[-1] if times else math.nan, most[0] >> 10, out.strip()[-90:] if failed else ""


def sympys(setup, code):
    timed = f"import time\nq = time.time()\n_a = ({code})\nprint(time.time() - q)"
    program = "\n".join([SETUP + setup, timed])
    try:
        run = subprocess.run([sys.executable, "-W", "ignore", "-c", program], capture_output=True, text=True, timeout=40)
    except subprocess.TimeoutExpired:
        return ">40"
    return run.stdout.strip()[:7] or run.stderr.strip()[-60:]


def compared(name, limit=30):
    """The seconds of SymPy and of rsympy, and whether the answers are alike."""
    n, setup, code = OPERATIONS[name]
    program = "\n".join([
        SETUP + f"N = {4 * n}\n{setup}", "import time", "_q = time.time()", f"_a = ({code})",
        "_q = time.time() - _q", "print(_q)", "print(_a)",
    ])  # fmt: skip

    def little_memory():
        resource.setrlimit(resource.RLIMIT_AS, (3 << 30, 3 << 30))

    def seconds(*command, **more):
        try:
            run = subprocess.run(command, capture_output=True, text=True, timeout=limit, preexec_fn=little_memory, **more)
        except subprocess.TimeoutExpired:
            return math.inf, ""
        text = run.stdout or run.stderr[-200:]
        if "input" in more:
            answer = json.loads(text)[-1] if text.startswith("[") else text
            text = answer.get("printed") if isinstance(answer, dict) else None
            text = text or str(answer)
        first, _, rest = text.partition("\n")
        try:
            return float(first), rest
        except ValueError:
            return math.nan, text

    (a, theirs) = seconds(sys.executable, "-W", "ignore", "-c", program)
    (b, mine) = seconds(ASK, input=json.dumps([["packages", "numpy"], ["run", program]]) + "\n")
    alike = "?" if math.inf in (a, b) else "same" if theirs == mine else f"DIFFERENT {theirs[-60:]!r} {mine[-60:]!r}"
    return a, b, alike


def compare(names):
    for name in names:
        a, b, alike = compared(name)
        print(f"{name:22} SymPy {a:9.4f} s, rsympy {b:9.4f} s, {a / b if b else 0:8.1f}x  {alike}", flush=True)


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if "--compare" in sys.argv:
        compare([name for name in OPERATIONS if not args or re.search(args[0], name)])
        return
    for name, (n, setup, code) in OPERATIONS.items():
        if args and not re.search(args[0], name):
            continue
        runs = [ours(f"N = {m}\n{setup}", code) for m in (n, 2 * n, 4 * n)]
        a, b, c = (r[0] for r in runs)
        line = f"{name:22} N={n:<6} {a:9.4f} {b:9.4f} {c:9.4f} s  {runs[-1][1]:5} MB  x{b / a:.1f} x{c / b:.1f} {runs[-1][2]}"
        if "--sympy" in sys.argv:
            line += f"  SymPy {sympys(f'N = {4 * n}' + chr(10) + setup, code)}"
        print(line, flush=True)


main()
