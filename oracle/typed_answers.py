"""Checks how typed answers are read and marked, with values that do not come
from SymPy.

    cargo build --release -p rsympy --example api_lines
    python oracle/typed_answers.py read SEED N [DEPTH]
    python oracle/typed_answers.py mark SEED N

`read` makes formulas whose value mpmath knows, writes each as a student types
it (LaTeX as MathQuill and MathLive write it, or by hand, and plain text), and
compares the value of what `Parser::only` read. SymPy is no key for this: it
reads `x(x + 1)` as a function `x`, and `4x\\sqrt{2}` as `4*sqrt(2)`. `mark` writes
an answer in another way or with a slip and compares `equivalent` with the
truth at five points.

Left over in `read`: a few with `/` before a product, which are ambiguous, and
tangents of huge numbers. In `mark`: `tan(x + 1)^2` and `sec(x + 1)^2 - 1`, which
SymPy's `simplify` does not see either. Nobody has used seeds above 1000000.
"""

import collections
import json
import os
import pathlib
import random
import signal
import subprocess
import sys

import mpmath as mp
import sympy

API = os.environ.get("RSYMPY_API", str(pathlib.Path(__file__).resolve().parent.parent / "target/release/examples/api_lines"))
mp.mp.dps = 30


FN={'sin':mp.sin,'cos':mp.cos,'tan':mp.tan,'sec':mp.sec,'csc':mp.csc,'cot':mp.cot,'ln':mp.log,'arcsin':mp.asin,'arccos':mp.acos,'arctan':mp.atan}
def val(n,env,natural=False):
    k=n[0]
    if k=='num': return mp.mpf(n[1])
    if k=='var': return env[n[1]]
    if k=='pi': return +mp.pi
    if k=='e': return +mp.e
    if k=='deg': return val(n[1],env,natural)*mp.pi/180
    if k=='neg': return -val(n[1],env,natural)
    v=[val(a,env,natural) for a in n[1:] if isinstance(a,tuple)]
    if k=='add': return v[0]+v[1]
    if k=='sub': return v[0]-v[1]
    if k=='mul': return v[0]*v[1]
    if k=='frac': return v[0]/v[1]
    if k=='pow': return mp.power(v[0],v[1])
    if k=='sqrt': return mp.sqrt(v[0])
    if k=='root': return mp.root(v[0],n[2]) 
    if k=='fn': return FN[n[1]](v[0])
    if k=='fnpow': return FN[n[1]](v[0])**n[3]
    if k=='fninv': return {'sin':mp.asin,'cos':mp.acos,'tan':mp.atan}[n[1]](v[0])
    if k=="log": return mp.log(v[0])/(1 if n[2]==10 and natural else mp.log(n[2]))
    if k=='abs': return abs(v[0])
    raise Exception(k)
class G:
    def __init__(s,seed,vars='xy'): s.r=random.Random(seed); s.vars=vars; s.style=s.r.choice(['mq','ml','loose'])
    def c(s,p): return s.r.random()<p
    def tree(s,d):
        r=s.r
        if d<=0 or s.c(.12):
            return r.choices([('num',str(r.randint(1,12))),('var',r.choice(s.vars)),('num',r.choice(['0.5','1.5','.25','2.75','0.1'])),('pi',),('e',)],[5,6,1,1,.7])[0]
        k=r.choices(['add','sub','mul','frac','pow','sqrt','root','fn','fnpow','fninv','log','abs','neg','epow','deg'],[5,4,7,4,4,2,.6,2.5,.8,.3,.7,.7,.8,1,.25])[0]
        t=lambda q=1: s.tree(d-q)
        if k in('add','sub','mul','frac'): return (k,t(),t())
        if k=='pow': return ('pow',t(),r.choice([('num','2'),('num','3'),('num','2'),('num','10'),('neg',('num','1')),('neg',('num','2')),('frac',('num','1'),('num','2')),('frac',('num','2'),('num','3')),('var',r.choice(s.vars)),t(2)]))
        if k=='epow': return ('pow',('e',),t())
        if k=='root': return ('root',t(),r.choice([3,4,5]))
        if k=='fn': return ('fn',r.choice(list(FN)),t())
        if k=='fnpow': return ('fnpow',r.choice(['sin','cos','tan','ln','sec']),t(),r.choice([2,3]))
        if k=='fninv': return ('fninv',r.choice(['sin','cos','tan']),t())
        if k=='log': return ('log',t(),r.choice([2,3,10,10,5]))
        if k=='deg': return ('fn',r.choice(['sin','cos','tan']),('deg',('num',str(r.choice([30,45,60,10,120])))))
        return (k,t())
    # precedence: 0 sum, 1 product, 2 unary neg, 3 atom-power base
    def par(s,t):
        o,c=('\\left(','\\right)') if s.style!='loose' or s.c(.4) else ('(',')')
        if s.style=='loose' and s.c(.08): o,c=('[',']')
        return o+t+c
    def grp(s,t):  # argument of ^ _ frac
        if len(t)==1 and (s.style=='mq' or s.style=='ml' or s.c(.5)): return t
        return '{'+t+'}'
    def sp(s): return s.r.choice([' ','','','\\ ','\\,']) if s.style=='loose' else ''
    def L(s,n):
        return s.lx(n)[0]
    def lx(s,n):
        """text, precedence: 0 sum,1 product,1.5 leading minus,3 atom, 2.5 power, 2 open function without brackets"""
        k=n[0]; q=s.sp
        if k=='num': return n[1],3
        if k=='var': return n[1],3
        if k=='pi': return '\\pi ',3
        if k=='e': return ('e',3)
        if k=='deg': return s.L(n[1])+s.r.choice(['^{\\circ}','^\\circ ','\\degree ','°']),2.5
        if k in('add','sub'):
            a,pa=s.lx(n[1]); b,pb=s.lx(n[2])
            if pb==0 and (k=='sub'  or s.c(.3)) or pb==1.5: b=s.par(b)
            return a+q()+('+' if k=='add' else '-')+q()+b,0
        if k=='neg':
            a,pa=s.lx(n[1])
            if pa in(0,1.5): a=s.par(a)
            return '-'+q()+a,1.5
        if k=='mul':
            a,pa=s.lx(n[1]); b,pb=s.lx(n[2])
            if pa in(0,): a=s.par(a)
            if pb in(0,1.5): b=s.par(b)
            impl = s.c(.75) and '/' not in a[-14:]
            if impl and pa==2: impl = False if not b.startswith('\\') or b.startswith('\\pi') or b.startswith(('\\left','\\frac','\\sqrt')) else True
            if impl and pa==2: # f x g y : fine only if b is function
                impl = n[2][0] in('fn','fnpow','log')
            if pa==2 and not impl: a=s.par(a)
            if impl and (b[0].isdigit() or b[0]=='.' ): impl=False
            if impl: return a+q()+b,(1.5 if pa==1.5 else 2 if pb==2 else 1)
            o=s.r.choice(['\\cdot ','\\cdot ','\\times ']) if s.c(.95) else '*'
            return a+q()+o+q()+b,(1.5 if pa==1.5 else 2 if pb==2 else 1)
        if k=='frac':
            a=s.L(n[1]); b=s.L(n[2])
            if s.style=='ml' and len(a)==1 and len(b)==1 and a.isdigit(): return '\\frac'+a+b,3
            c='\\frac'
            if s.style=='loose':
                if s.c(.2): c='\\dfrac'
                if s.c(.25):
                    a,pa=s.lx(n[1]); b,pb=s.lx(n[2])
                    if pa in(0,2): a=s.par(a)
                    if pb<2.5: b=s.par(b)
                    return a+'/'+b,(1.5 if pa==1.5 else 1)
            return c+'{'+a+'}{'+b+'}',3
        if k=='pow':
            a,pa=s.lx(n[1]); b=s.L(n[2])
            if pa<3 or n[1][0]in('frac','pow','fn','fnpow','log','fninv') : a=s.par(a)
            return a+'^'+s.grp(b),2.5
        if k=='sqrt':
            a=s.L(n[1])
            return ('\\sqrt'+a if s.style=='ml' and len(a)==1 and a.isdigit() else '\\sqrt{'+a+'}'),3
        if k=='root': return '\\sqrt['+str(n[2])+']{'+s.L(n[1])+'}',3
        if k=='abs': 
            a=s.L(n[1]); return ('|'+a+'|' if s.style=='loose' else '\\left|'+a+'\\right|'),3
        if k in('fn','fnpow','fninv','log'):
            i=n[1] if k!='log' else n[1]
            name='\\'+n[1] if k!='log' else '\\log'+('' if n[2]==10 else '_'+s.grp(str(n[2])))
            if k=='fnpow': name+='^'+s.grp(str(n[3]))
            if k=='fninv': name+='^{-1}'
            arg=n[2] if k!='log' else n[1]
            a,pa=s.lx(arg)
            simple = arg[0] in('num','var','pi','deg') or (arg[0]=='mul' and arg[1][0]=='num' and arg[2][0]in('var','pi') and not any(x in a for x in('cdot','times','*'))) or arg[0]=='frac' and a.startswith('\\frac') or arg[0]=='sqrt'
            if simple and s.c(.4) and not a.startswith('.'):
                gap='' if a.startswith('\\') or name[-1] in '}0123456789' and a[0]!='.' else ' '
                return name+gap+a,2
            return name+s.par(a),2.6
        raise Exception(k)
    # plain text
    def T(s,n): return s.tx(n)[0]
    def tx(s,n):
        k=n[0]; g=(lambda: s.r.choice(['',' ','']))
        P=lambda t:'('+t+')'
        if k=='num' or k=='var': return n[1],3
        if k in('pi','e'): return k,3
        if k=='deg': return s.T(n[1])+'°',2.5
        if k in('add','sub'):
            a,_=s.tx(n[1]); b,pb=s.tx(n[2])
            if pb==0 and k=='sub' or pb==1.5: b=P(b)
            return a+g()+'+-'[k=='sub']+g()+b,0
        if k=='neg':
            a,p=s.tx(n[1]); return '-'+(P(a) if p in(0,1.5) else a),1.5
        if k=='mul':
            a,pa=s.tx(n[1]); b,pb=s.tx(n[2])
            if pa in(0,2): a=P(a)
            if pb in(0,1.5): b=P(b)
            if n[1][0]=='num' and b[0].isalpha() and not b.startswith('e') and s.c(.7): return a+g()+b,pb if pb==2 else 1
            if (a[-1]==')' or n[1][0] in('num','var')) and b[0]=='(' and s.c(.7) : return a+b,1
            if n[1][0]=='var' and n[2][0]=='var' and s.c(.7): return a+s.r.choice(['',' '])+b,1
            return a+g()+'*'+g()+b,2 if pb==2 else 1
        if k=='frac':
            a,pa=s.tx(n[1]); b,pb=s.tx(n[2])
            if pa in(0,2): a=P(a)
            if pb<2.5: b=P(b)
            return a+g()+'/'+g()+b,1
        if k=='pow':
            a,pa=s.tx(n[1]); b,pb=s.tx(n[2])
            if pa<3: a=P(a)
            if pb<3: b=P(b)
            return a+s.r.choice(['^','^','**'])+b,2.5
        if k=='sqrt': return 'sqrt('+s.T(n[1])+')',3
        if k=='root': return 'root('+s.T(n[1])+', '+str(n[2])+')',3
        if k=='abs': return 'abs('+s.T(n[1])+')',3
        t={'arcsin':'asin','arccos':'acos','arctan':'atan'}
        if k=='fninv': return 'a'+n[1]+'('+s.T(n[2])+')',3
        if k=='log': return ('log('+s.T(n[1])+', '+str(n[2])+')'),3
        if k=='fn':
            if n[2][0] in('var','num') and s.c(.4): return t.get(n[1],n[1])+' '+s.T(n[2]),2
            return t.get(n[1],n[1])+'('+s.T(n[2])+')',3
        if k=='fnpow': 
            return s.r.choice([n[1]+'('+s.T(n[2])+')^'+str(n[3]), n[1]+'^'+str(n[3])+'('+s.T(n[2])+')']),2.5
        raise Exception(k)

N=lambda x:('num',str(x))
class V(G):
    def __init__(s,seed): super().__init__(seed); s.style=s.r.choice(['mq','ml'])
    def small(s): return s.r.randint(2,9)
    def base(s):
        r=s.r; x=('var','x'); y=('var','y'); a,b,c=[N(s.small()) for _ in range(3)]
        lin=lambda: r.choice([('add',('mul',N(s.small()),x),N(s.small())),('sub',x,N(s.small())),('add',x,N(s.small())),('sub',N(s.small()),('mul',N(s.small()),x))])
        fn=lambda u:('fn',r.choice(['sin','cos','tan','ln','sec','arctan']),u)
        q=r.randrange(16)
        ar=r.choice([x,('mul',N(2),x),('mul',a,x),('frac',x,N(2)),lin()])
        return [lambda:('mul',lin(),lin()),lambda:('pow',lin(),N(r.choice([2,3]))),lambda:('frac',lin(),lin()),
          lambda:('add',('frac',a,lin()),('frac',b,lin())),lambda:('mul',a,('pow',('e',),('mul',b,x))),
          lambda:('mul',a,fn(ar)),lambda:('add',('mul',a,fn(ar)),b),lambda:('fnpow',r.choice(['sin','cos','tan']),ar,2),
          lambda:('mul',('fn','sin',ar),('fn','cos',ar)),lambda:('fn','ln',('mul',a,('pow',x,b))),
          lambda:('log',('mul',a,x),r.choice([2,3,10])),lambda:('mul',a,('sqrt',N(r.choice([2,8,12,18,50,3])))),
          lambda:('frac',a,('sqrt',N(r.choice([2,3,5])))),lambda:('mul',a,('pow',('frac',N(s.small()),N(s.small())),x)),
          lambda:('sqrt',('mul',N(r.choice([4,9,8,12])),('pow',x,N(2)))),lambda:('add',('mul',a,('pow',x,N(2))),('mul',lin(),y))][q]()
    def same(s,n):
        """another writing with the same value where x, y > 0"""
        if n[0] in('num','var','pi','e'):
            if n[0]=='num' and s.c(.08): return ('frac',N(2*int(n[1])),N(2))
            return n
        n=tuple(s.same(a) if isinstance(a,tuple) else a for a in n); k=n[0]; r=s.r
        if k in('add','mul') and s.c(.5): n=(k,n[2],n[1])
        if k=='mul' and n[2][0] in('add','sub') and s.c(.5): return (n[2][0],('mul',n[1],n[2][1]),('mul',n[1],n[2][2]))
        if k=='mul' and n[1][0] in('add','sub') and s.c(.5): return (n[1][0],('mul',n[1][1],n[2]),('mul',n[1][2],n[2]))
        if k=='sub' and s.c(.3): return ('add',('neg',n[2]),n[1])
        if k=='sub' and s.c(.2): return ('neg',('sub',n[2],n[1]))
        if k=='pow' and n[2]==N(2) and s.c(.4): return ('mul',n[1],n[1])
        if k=='frac' and s.c(.3): return ('mul',n[1],('pow',n[2],('neg',N(1))))
        if k=='frac' and n[1][0] in('add','sub') and s.c(.4): return (n[1][0],('frac',n[1][1],n[2]),('frac',n[1][2],n[2]))
        if k=='fnpow' and n[1]=='sin' and s.c(.5): return s.r.choice([('sub',N(1),('fnpow','cos',n[2],2)),('frac',('sub',N(1),('fn','cos',('mul',N(2),n[2]))),N(2))])
        if k=='fnpow' and n[1]=='tan' and s.c(.5): return ('sub',('fnpow','sec',n[2],2),N(1))
        if k=='fn' and n[1]=='tan' and s.c(.5): return ('frac',('fn','sin',n[2]),('fn','cos',n[2]))
        if k=='fn' and n[1]=='sec' and s.c(.5): return ('frac',N(1),('fn','cos',n[2]))
        if k=='fn' and n[1]=='sin' and n[2][0]=='mul' and n[2][1]==N(2) and s.c(.5): return ('mul',N(2),('mul',('fn','sin',n[2][2]),('fn','cos',n[2][2])))
        if k in('fn','log') and (n[1]=='ln' or k=='log'):
            a=n[2] if k=='fn' else n[1]; m=(lambda u:('fn','ln',u)) if k=='fn' else (lambda u:('log',u,n[2]))
            if a[0]=='mul' and s.c(.5): return ('add',m(a[1]),m(a[2]))
            if a[0]=='pow' and s.c(.5): return ('mul',a[2],m(a[1]))
            if k=='log' and s.c(.3): return ('frac',('fn','ln',a),('fn','ln',N(n[2])))
        if k=='sqrt' and s.c(.3): return ('pow',n[1],('frac',N(1),N(2)))
        if k=='pow' and n[1]==('e',) and n[2][0] in('add',) and s.c(.5): return ('mul',('pow',n[1],n[2][1]),('pow',n[1],n[2][2]))
        return n
    def nodes(s,n,p=()):
        yield p,n
        for i,a in enumerate(n):
            if isinstance(a,tuple): yield from s.nodes(a,p+(i,))
    def put(s,n,p,new):
        return new if not p else n[:p[0]]+(s.put(n[p[0]],p[1:],new),)+n[p[0]+1:]
    def slip(s,n):
        for _ in range(20):
            p,a=s.r.choice(list(s.nodes(n))); k=a[0]
            if k=='num': new=N(int(a[1])+s.r.choice([1,-1,2])) if s.c(.7) else ('neg',a)
            elif k=='add': new=('sub',)+a[1:]
            elif k=='sub': new=s.r.choice([('add',)+a[1:],('sub',a[2],a[1])])
            elif k=='frac': new=('frac',a[2],a[1])
            elif k=='fn': new=('fn',s.r.choice(['sin','cos','ln','tan']),a[2])
            elif k=='mul': new=s.r.choice([a[1],a[2],('add',)+a[1:]])
            elif k in('sqrt','pow'): new=a[1]
            else: continue
            return s.put(n,p,new)
        return n
def cval(n,env):
    try: v=mp.mpmathify(val(n,env)); return v if mp.isfinite(v) else None
    except Exception: return None
P=[{'x':mp.mpf('1.373'),'y':mp.mpf('0.617')},{'x':mp.mpf('4.21'),'y':mp.mpf('2.9')},{'x':mp.mpf('.219'),'y':mp.mpf('7.3')}]
M=[{'x':mp.mpf('-1.373'),'y':mp.mpf('-0.617')},{'x':mp.mpf('-6.21'),'y':mp.mpf('2.9')}]
def truth(a,b):
    def cmp(pts):
        o=[]
        for e in pts:
            u,v=cval(a,e),cval(b,e)
            if u is not None and v is not None: o.append(abs(u-v)<1e-15*(1+abs(u)))
        return o
    p,m=cmp(P),cmp(M)
    if not p: return None
    if not all(p): return 'wrong'
    return 'right' if m and all(m) else 'right for x>0'

def ask(lines):
    r = subprocess.run([API, "3000"], input="".join(json.dumps(l) + "\n" for l in lines), stdout=subprocess.PIPE, text=True)
    out = [json.loads(l) for l in r.stdout.splitlines()]
    assert len(out) == len(lines), f"the program ended at {lines[len(out)]}"
    return out


NAMES = dict(vars(sympy))
XY = sympy.symbols("x y")
ONLY = {"only": ["x", "y"], "e": True, "degrees": True}
TEXT = ONLY | {"implicit": True}


def number(text, env):
    return mp.mpmathify(sympy.lambdify(XY, eval(text, NAMES), "mpmath")(env["x"], env["y"]))


class TooLong(Exception):
    pass


def late(*_):
    raise TooLong


def reading(seed, count, depth):
    signal.signal(signal.SIGALRM, late)
    counts, made = collections.Counter(), []
    for i in range(seed, seed + count):
        g = G(i)
        t = g.tree(depth)
        made.append((t, g.L(t), g.T(t)))
    asked = [[["read_latex", l, ONLY], ["read_latex", l, ONLY | {"exact": True}], ["read", p, TEXT], ["read", p, TEXT | {"exact": True}]] for _, l, p in made]
    for (t, l, p), steps in zip(made, ask(asked)):
        for kind, text, (got, _) in zip(["latex", "latex exact", "text", "text exact"], [l, l, p, p], steps):
            if "e" not in got:
                counts[kind, "refused"] += 1
                if "a sum or a product" not in str(got):
                    print(f"refused, {kind}: {text}   {str(got)[:150]}")
                continue
            same = []
            for env in (P[0], M[0]):
                # (the tangent of a tower of powers takes mpmath for ever)
                signal.alarm(2)
                try:
                    want, have = val(t, env, kind.startswith("latex")), number(got["e"], env)
                    if mp.isfinite(want) and mp.isfinite(have):
                        same.append(abs(want - have) <= 1e-12 * (1 + abs(want)))
                except (ArithmeticError, ValueError, TypeError, NameError, KeyError, TooLong):
                    pass
                finally:
                    signal.alarm(0)
            # (`x(3)` with a function `x` has no value either)
            result = "wrong" if False in same or "Function(" in got["e"] else "right" if same else "no value"
            counts[kind, result] += 1
            if result == "wrong":
                print(f"WRONG, {kind}: {text}   read as {eval(got['e'], NAMES)}")
    return counts


def marking(seed, count):
    counts, made, times = collections.Counter(), [], collections.defaultdict(list)
    for i in range(seed, seed + count):
        g = V(i)
        key = g.base()
        answer = g.same(key)
        if g.c(0.5):
            answer = g.slip(answer)
        if t := truth(key, answer):
            made.append((t, g.T(key), g.L(answer)))
    asked = [[["read", k, TEXT | {"exact": True}], ["read_latex", a, ONLY | {"exact": True, "log10": True}], ["equivalent", {"at": 0}, {"at": 1}], ["compare", {"at": 0}, {"at": 1}]] for _, k, a in made]
    for (t, k, a), steps in zip(made, ask(asked)):
        got = steps[2][0].get("j", "no answer")
        counts[t, got] += 1
        if steps[3][1] > 100:
            print(f"slow: {steps[3][1]:.0f} ms, {a} for {k}")
        if t != "right for x>0" and got is not (t == "right"):
            print(f"{'WRONG' if got is True else 'missed'}: {a} for {k} is {t}, marked {got}")
        # `compare` may leave open what is right, but must not call it different
        second = steps[3][0].get("j", "no answer")
        counts["compare", t, second] += 1
        times["equivalent", t].append(steps[2][1])
        times["compare", t].append(steps[3][1])
        if (t, second) in [("right", "different"), ("wrong", "equal"), ("wrong", "same values")]:
            print(f"WRONG by compare: {a} for {k} is {t}, called {second}")
            counts["wrong", True] += 1
        elif t == "wrong" and second != "different" and got is False:
            print(f"open: {a} for {k}, {second}, is wrong")
        elif t == "right" and second != "equal":
            print(f"open: {a} for {k}, {second}")
    for (what, t), ms in sorted(times.items()):
        ms.sort()
        print(f"{what}, {t}: half below {ms[len(ms) // 2]:.1f} ms, 99% {ms[len(ms) * 99 // 100]:.1f}, longest {ms[-1]:.1f}")
    return counts


if __name__ == "__main__":
    what, seed, count, *depth = sys.argv[1:]
    counts = marking(int(seed), int(count)) if what == "mark" else reading(int(seed), int(count), int((depth or [3])[0]))
    print(", ".join(f"{' '.join(map(str, k))}: {n}" for k, n in sorted(counts.items(), key=str)))
    # (in `read` a few of 10,000 are no mistakes, see above)
    sys.exit(counts["wrong", True] > 0 if what == "mark" else any("wrong" in k for k in counts))
