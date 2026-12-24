"""The programs of gen_diff_physics.py: for each area the modules whose names they use, and
functions that write one program each with a random generator."""


def scalar(r, names="a b", numbers="1 2 3 -1 -2 1/2"):
    """A small expression as text."""
    pick = lambda s: r.choice(s.split())  # noqa: E731
    n = pick(numbers)
    n = f"Rational({n.replace('/', ', ')})" if "/" in n else n
    v = pick(names)
    return r.choice([n, v, v, f"{n}*{v}", f"({v} + {n})", f"{v}**2", f"({v}*{pick(names)} - {n})"])


def one(*texts):
    """A program out of a list, for what has no random parts."""
    todo = []

    def program(r):
        if not todo:
            todo.extend(reversed(texts))
        return todo.pop()
    return program


# --- quantum ----------------------------------------------------------------

def q_product(r, names="ABC", most=3):
    fs = []
    for _ in range(r.randint(1, most)):
        f = r.choice(names)
        fs.append(r.choice([f, f, f"Dagger({f})", f"{f}**2"]))
    c = r.choice(["", "", "2*", "a*", "I*", "-"])
    return c + "*".join(fs)


OPS = "A, B, C = [Operator(n) for n in 'ABC']\na, b = symbols('a b')\n"


def q_commutator(r):
    cls = r.choice(["Commutator", "AntiCommutator", "Commutator"])
    x, y = q_product(r), q_product(r)
    if r.random() < .4:
        x += " + " + q_product(r)
    e = f"{cls}({x}, {y})"
    return OPS + f"c = {e}\nreturn [str(c), " + r.choice([
        "c.expand(commutator=True)", "c.doit()", "Dagger(c)", "latex(c)", "pretty(c)", "c.args",
        "c.expand(commutator=True).doit()", "srepr(c)", "expand(c.doit())"]) + "]"


def q_brakets(r):
    ks = ["k", "l", "Dagger(k)", "Dagger(l)", "A", "Dagger(A)", "OuterProduct(k, Dagger(l))",
          "InnerProduct(Dagger(k), l)", "a", "2"]
    e = "*".join(r.choice(ks) for _ in range(r.randint(2, 5)))
    return (OPS + f"k, l = Ket('k'), Ket('l', a)\ne = {e}\nreturn [str(e), "
            + r.choice(["Dagger(e)", "qapply(e)", "qapply(e, ip_doit=False)", "latex(e)", "srepr(e)",
                        "e.is_commutative", "type(e).__name__", "pretty(e)"]) + "]")


def q_tensor(r):
    t = lambda: f"TensorProduct({q_product(r, most=2)}, {q_product(r, most=2)})"  # noqa: E731
    e = r.choice([f"{t()}*{t()}", t(), f"{t()} + {t()}", f"Dagger({t()}*{t()})", f"{t()}**2",
                  f"Commutator({t()}, {t()})", f"TensorProduct(A + {scalar(r)}*B, C)"])
    return OPS + f"e = {e}\nreturn [str(e), " + r.choice([
        "tensor_product_simp(e)", "e.expand(tensorproduct=True)", "Dagger(e)", "latex(e)", "e.doit()",
        "qapply(e*TensorProduct(Ket('x'), Ket('y')))", "pretty(e)"]) + "]"


def bits(r, n):
    return "".join(r.choice("01") for _ in range(n))


def gate(r, n):
    a, b = r.sample(range(n), 2)
    return r.choice([f"{r.choice('HXYZST')}({a})"] * 3 + [
        f"CNOT({a}, {b})", f"SWAP({a}, {b})", f"CGate({a}, {r.choice('XYZH')}({b}))", f"CPHASE({a}, {b})",
        f"PhaseGate({a})", f"IdentityGate({a})", f"CGateS(({a},), X({b}))", f"UGate(({a},), Matrix([[a, 1], [1, 0]]))"])


def q_gates(r):
    n = r.randint(2, 3)
    c = "*".join(gate(r, n) for _ in range(r.randint(1, 4)))
    return f"a = Symbol('a')\nc = {c}\nreturn [str(c), " + r.choice([
        f"qapply(c*Qubit('{bits(r, n)}'))", f"qapply(c*(Qubit('{bits(r, n)}') + I*Qubit('{bits(r, n)}')))",
        f"represent(c, nqubits={n})", f"represent(c*Qubit('{bits(r, n)}'), nqubits={n})", "gate_simp(c)",
        "gate_sort(c)", "Dagger(c)", "latex(c)", "pretty(c)", "c.doit()", "srepr(c)",
        f"measure_all(qapply(c*Qubit('{bits(r, n)}')))",
        f"measure_partial(qapply(c*Qubit('{bits(r, n)}')), ({r.randrange(n)},))",
        f"measure_all(qapply(H(0)*c*Qubit('{bits(r, n)}')))"]) + "]"


def q_gate_parts(r):
    n = r.randint(2, 4)
    g = gate(r, n)
    return (f"a = Symbol('a')\ng = {g}\nreturn [g.{r.choice(['label', 'targets', 'nqubits', 'min_qubits', 'gate_name', 'hilbert_space', 'args'])}, "
            f"Commutator(g, {gate(r, n)}).doit(), g**2, g**{r.choice(['0', '3', '-1', 'a'])}]")


def q_qubits(r):
    n = r.randint(2, 4)
    q = f"Qubit('{bits(r, n)}')"
    ints = f"IntQubit({r.randint(0, 9)}{r.choice(['', ', nqubits=4', ', nqubits=2'])})"
    x = r.choice([q, ints, f"QubitBra('{bits(r, n)}')", f"IntQubitBra({r.randint(0, 6)})"])
    return f"q = {x}\nreturn [q, str(q), latex(q), q.dimension, q.nqubits, " + r.choice([
        "Dagger(q)", f"q.flip({r.randrange(n)})", "q.qubit_values", "Qubit(q)", "IntQubit(q)", f"q[{r.randrange(n)}]",
        "matrix_to_qubit(represent(q))", "represent(q)", f"qapply(Dagger(q)*Qubit('{bits(r, n)}'))", "q.as_int()",
        "matrix_to_density(represent(Dagger(q)*q) if isinstance(q, QubitBra) else represent(q*Dagger(q)))", "q.hilbert_space"]) + "]"


def q_qft(r):
    a, b = r.randint(0, 1), r.randint(2, 4)
    return f"q = {r.choice(['QFT', 'IQFT'])}({a}, {b})\nreturn [q, q.decompose(), " + r.choice([
        "Dagger(q)", "q.size", "q.omega", f"qapply(q*Qubit('{bits(r, b)}'))", f"represent(q, nqubits={b})", "q.gate_name",
        f"Fourier({a}, {b})", f"RkGate({a}, {b})", f"RkGate({a}, {b}).k", f"represent(RkGate({a}, {b}), nqubits={a + 1})"]) + "]"


def half(r, most=4):
    n = r.randint(0, most)
    m = r.randrange(-n, n + 1, 2) if n else 0
    s = lambda k: str(k // 2) if k % 2 == 0 else f"Rational({k}, 2)"  # noqa: E731
    return s(n), s(m)


SPIN = ["Jx", "Jy", "Jz", "Jplus", "Jminus", "J2"]


def q_spin(r):
    j, m = half(r)
    ax = r.choice("xyz")
    k = f"J{ax}Ket({j}, {m})"
    e = "*".join(r.choice(SPIN) for _ in range(r.randint(1, 2)))
    return f"k = {k}\nreturn [str(k), " + r.choice([
        f"qapply({e}*k)", f"k.rewrite('J{r.choice('xyz')}')", f"represent(k, basis=J{r.choice('xyz')})",
        f"represent({r.choice(SPIN)}, basis=Jz, j={j})", "Dagger(k)", "k.hilbert_space", "latex(k)", "pretty(k)",
        f"({e}).doit()", f"Commutator({r.choice(SPIN)}, {r.choice(SPIN)}).doit()",
        f"qapply(Dagger(k)*J{r.choice('xyz')}Ket({j}, {m})).doit()", f"({r.choice(SPIN)}).rewrite('{r.choice(['xyz', 'plusminus'])}')",
        f"Rotation.D({j}, {m}, {m}, pi, pi/2, 0).doit()", f"Rotation.d({j}, {m}, {half(r)[1]}, pi/{r.randint(1, 4)}).doit()",
        f"qapply(Rotation(0, pi/2, 0)*k)", f"WignerD({j}, {m}, {m}, 0, pi/2, 0)"]) + "]"


def q_couple(r):
    (j1, m1), (j2, m2) = half(r, 3), half(r, 2)
    return (f"t = TensorProduct(JzKet({j1}, {m1}), JzKet({j2}, {m2}))\nreturn [str(t), " + r.choice([
        "couple(t)", "uncouple(couple(t))", f"qapply(TensorProduct({r.choice(SPIN)}, 1)*t)",
        f"CG({j1}, {m1}, {j2}, {m2}, {j1} + {j2}, {m1} + {m2}).doit()",
        f"JzKetCoupled({j1} + {j2}, {m1} + {m2}, ({j1}, {j2}))", f"uncouple(JzKetCoupled({j1} + {j2}, {m1} + {m2}, ({j1}, {j2})))",
        f"qapply(Jz*JzKetCoupled({j1} + {j2}, {m1} + {m2}, ({j1}, {j2})))",
        f"JzKetCoupled({j1} + {j2}, {m1} + {m2}, ({j1}, {j2})).rewrite('Jx')", "t.rewrite('Jx')", "couple(2*t + t)"]) + "]")


def q_cg(r):
    x = [half(r, 3) for _ in range(3)]
    js = ", ".join(f"{j}, {m}" for j, m in x)
    j = [half(r, 3)[0] for _ in range(6)]
    c = r.choice([f"CG({js})", f"Wigner3j({js})", f"Wigner6j({', '.join(j)})", f"Wigner9j({', '.join(j)}, 1, 1, 1)"])
    return f"c = {c}\nreturn [c, str(c), latex(c), pretty(c), c.is_symbolic, c.doit()" + r.choice(["", ", cg_simp(2*c)"]) + "]"


def q_boson(r):
    d = lambda: r.choice(["a", "Dagger(a)", "a", "Dagger(a)", "b", "c", "Dagger(c)", "n"])  # noqa: E731
    e = "*".join(d() for _ in range(r.randint(1, 4)))
    n = r.randint(0, 3)
    return ("a, b = BosonOp('a'), BosonOp('b')\nc = FermionOp('c')\nn = Symbol('n', integer=True)\n"
            f"e = {e}\nreturn [e, " + r.choice([
                "normal_ordered_form(e)", "normal_order(e)", "latex(e)", f"qapply(e*BosonFockKet({n}))",
                f"qapply(e*FermionFockKet({min(n, 1)}))", "Dagger(e)", "pretty(e)", "Commutator(a, Dagger(a)).doit()",
                "normal_ordered_form(e + a*Dagger(a), recursive_limit=3)", "AntiCommutator(c, Dagger(c)).doit()",
                f"qapply(a*BosonCoherentKet({n}))", f"qapply(BosonFockBra({n})*BosonFockKet({r.randint(0, 3)}))",
                "Commutator(e, Dagger(a)).doit()", "normal_ordered_form(e, independent=True)",
                f"InnerProduct(BosonCoherentBra(n), BosonCoherentKet({n})).doit()"]) + "]")


def q_pauli(r):
    names = ["SigmaX", "SigmaY", "SigmaZ", "SigmaPlus", "SigmaMinus"]
    lab = lambda: r.choice(["", "", "'a'", "1"])  # noqa: E731
    fs = [f"{r.choice(names)}({lab()})" for _ in range(r.randint(1, 4))]
    return f"e = {'*'.join(fs)}\nreturn [e, " + r.choice([
        "qsimplify_pauli(e)", "Dagger(e)", "latex(e)", f"qapply(e*SigmaZKet({r.randint(0, 1)}))", f"Commutator({fs[0]}, {fs[-1]}).doit()",
        f"AntiCommutator({fs[0]}, {fs[-1]}).doit()", f"represent({fs[0]})", f"represent(SigmaZKet({r.randint(0, 2)}))", "e**2", f"{fs[0]}**3",
        f"InnerProduct(SigmaZBra(0), SigmaZKet({r.randint(0, 1)})).doit()", "qsimplify_pauli(2*e + I*e*SigmaX())"]) + "]"


def q_density(r):
    p = r.choice(["0.5", "Rational(1, 3)", "p"])
    a, b = f"Qubit('{bits(r, 2)}')", f"Qubit('{bits(r, 2)}')"
    return f"p = Symbol('p')\nd = Density([{a}, {p}], [{b}, 1 - {p}])\nreturn [d, str(d), " + r.choice([
        "d.doit()", "d.states()", "d.probs()", f"d.apply_op({r.choice('XHZ')}(0))", "represent(d, nqubits=2)", "latex(d)",
        "Tr(d).doit()", "Tr(d, [0]).doit()", "d.get_state(0)", "d.get_prob(1)", "d[0]", "qapply(Tr(d, [1]))",
        "fidelity(represent(d, nqubits=2), represent(d, nqubits=2))", "entropy(represent(d, nqubits=2))"]) + "]"


def q_hilbert(r):
    s = lambda: r.choice(["ComplexSpace(2)", "ComplexSpace(n)", "FockSpace()", "L2(Interval(0, oo))", "HilbertSpace()", "ComplexSpace(3)"])  # noqa: E731
    e = s()
    for _ in range(r.randint(0, 2)):
        e = r.choice([f"({e}) * {s()}", f"({e}) + {s()}", f"({e})**{r.randint(1, 3)}", f"({e})**n"])
    return f"n = Symbol('n')\nh = {e}\nreturn [h, str(h), latex(h), pretty(h), h.dimension, " + r.choice([
        "Ket('a') in h", "h.args", "h*h", "h + h", "h**0", "h == h"]) + "]"


def q_sho(r):
    e = "*".join(r.choice(["a", "ad", "N", "H", "X", "Px"]) for _ in range(r.randint(1, 3)))
    n = r.choice(["0", "1", "2", "n"])
    return ("a, ad = LoweringOp('a'), RaisingOp('a')\nN, H = NumberOp('N'), Hamiltonian('H')\nn = Symbol('n', integer=True)\n"
            "X, Px = a, ad\n"
            f"e = {e}\nreturn [e, " + r.choice([
                f"qapply(e*SHOKet({n}))", "e.doit()", "Commutator(e, a).doit()", f"represent({r.choice(['a', 'ad', 'N', 'H'])}, basis=N, ndim=4, format='sympy')",
                "Dagger(e)", "latex(e)", f"qapply(SHOBra({n})*SHOKet({r.choice('012')})).doit()", f"represent(SHOKet({r.choice('012')}), basis=N, ndim=4)",
                f"({r.choice(['a', 'ad', 'N', 'H'])}).rewrite('{r.choice(['xp', 'a', 'N', 'H'])}').doit()"]) + "]")


def q_cartesian(r):
    return "x, y = symbols('x y', real=True)\nreturn [" + r.choice([
        "qapply(X*XKet(x))", "qapply(XBra(y)*X*XKet(x)).doit()", "represent(XKet(x))", "represent(XKet(x), basis=P)", "represent(PxKet())", "represent(X)",
        "represent(PxKet(), basis=XOp)", "(XBra(x)*PxKet(y)).doit()", "Commutator(X, Px).doit()", "Commutator(Y, Px).doit()", "represent(Px)",
        "represent(X*Px)", "qapply(Y*PositionKet3D(x, y, 0))", "PositionKet3D(x, y, 1).position_z", "XKet(x).position", "XKet().hilbert_space", "Dagger(PxKet(y))",
        "qapply(PositionBra3D(0, x, 1)*PositionKet3D(x, y, 0)).doit()", "enumerate_states(XKet(), 2)", "enumerate_states(XKet(x), [1, 4])", "rep_expectation(X)", "rep_innerproduct(XKet(x))",
        "get_basis(XKet(x))", "get_basis(X, start_index=2)", "integrate_result(sin(x), x)", "represent(PxOp())"]).replace("basis=P)", "basis=PxOp())") + "]"


def q_diffop(r):
    f = r.choice(["Derivative(f(x), x)", "f(x)*x", "Derivative(f(x), x, 2) + f(x)", "1/x*f(x)"])
    return (f"f = Function('f')\nx = Symbol('x')\nd = DifferentialOperator({f}, f(x))\nw = Wavefunction({r.choice(['x**2', 'sin(x)', '1/x', 'exp(-x**2)'])}, "
            f"{r.choice(['x', '(x, 0, 1)', '(x, -oo, oo)'])})\nreturn [d, " + r.choice([
                "qapply(d*w)", "d.variables", "d.function", "d.expr", "sorted(d.free_symbols, key=str)", "latex(d)", "pretty(d)", "w.norm", "w.is_normalized", "w.prob()", "w(2)", "w(3*x)",
                "w.limits", "w.is_commutative", "w.normalize()", "qapply(d*w).expr", "diff(d, x)"]) + "]")


def q_search(r):
    gs = ", ".join(sorted({f"{r.choice('XYZH')}({r.randint(0, 1)})" for _ in range(3)} | {f"CNOT({r.choice(['0, 1', '1, 0'])})"}))
    c = ", ".join(gate(r, 2) for _ in range(r.randint(2, 4))).replace("(a)", "(0)")
    return f"a = Symbol('a')\nc = ({c}, )\nreturn [" + r.choice([
        f"sorted(bfs_identity_search([{gs}], 2, max_depth=2), key=lambda i: str(i.args))", f"is_scalar_matrix(c, 2, True)", "GateIdentity(*c)", "sorted(generate_gate_rules(c), key=str)",
        "sorted(generate_equivalent_ids(c), key=str)", f"kmp_table(c)", f"find_subcircuit(c + c, c[1:])", f"replace_subcircuit(c + c, c[:2], (X(0),))",
        "ll_op(c, ())", "rl_op((), c)", "lr_op(c, ())", "rr_op((), c)", "is_degenerate({GateIdentity(*c)}, c)", "is_reducible(c, 2, 1, 3)", "convert_to_real_indices(c, {})",
        "kmp_table(('a', 'b', 'a', 'a'))"]) + "]"


def q_misc(r):
    return r.choice([
        f"return [getr({r.randint(1, 9)}, {r.randint(1, 9)}, {r.randint(2, 9)}), continued_fraction(Rational({r.randint(1, 30)}, {r.randint(1, 30)}))]",
        f"g = superposition_basis({r.randint(1, 3)})\nreturn [g, qapply(WGate({r.randint(1, 3)})*g)]",
        f"v = OracleGate({r.randint(2, 3)}, lambda q: q == IntQubit({r.randint(0, 3)}, nqubits=q.nqubits))\nreturn [v, v.targets, qapply(v*IntQubit({r.randint(0, 3)}, nqubits=v.nqubits)), latex(v)]",
        f"f = lambda q: q == IntQubit({r.randint(0, 3)}, nqubits=q.nqubits)\nreturn apply_grover(f, {r.randint(1, 2)}, iterations={r.randint(1, 2)})",
        f"k = PIABKet({r.choice(['1', '2', 'n'])})\nreturn [k, represent(k), PIABHamiltonian('H').hilbert_space, qapply(PIABHamiltonian('H')*k), (Dagger(k)*PIABKet(2)).doit()]".replace("'n'", "n").replace("(n)", "(Symbol('n'))"),
        f"q = Qasm('qubit q_0', 'qubit q_1', 'h q_0', 'cnot q_{r.randint(0, 1)},q_0' if {r.randint(0, 1)} else 'x q_1')\nreturn [q.get_circuit(), q.labels]",
        f"o = state_to_operators({r.choice(['XKet()', 'PxKet()', 'JxKet(1, 1)', 'JzBra(1, 0)', 'JzKet(1, 0)', 'PxBra()'])})\nreturn sorted([str(x) for x in o]) if isinstance(o, set) else o",
        f"return [operators_to_state({r.choice(['XOp', 'PxOp', 'JzOp', "JzOp('J')", 'YOp'])})]",
        "A, B, k = Operator('A'), Operator('B'), Ket('k')\nreturn " + r.choice(["Tr(A*B)", "Tr(B*A)", "Tr(2*A*k)", "Tr(k*Dagger(k)).doit()", "[Tr(A*B*A), Tr(A*B)**2, Tr(A).permute(1), Tr(A*B).permute(1), Tr(A*B).is_number]", "Tr(A + B)", "Tr(Matrix([[1, 2], [2, 3]]))"]),
        "t = Symbol('t')\nk = TimeDepKet(" + r.choice(["'psi', t=t", "'a', 'b', t='t'", "0, t=2*t"]) + ")\nreturn [k, k.time, k.label, k.dual, k.dual_class(), latex(k), pretty(k), srepr(k)]",
        "A = Operator('A')\nreturn [" + r.choice(["IdentityOperator()*A", "A*IdentityOperator(3)", "IdentityOperator(2)", "represent(IdentityOperator(), basis=Jz, j=1)", "UnitaryOperator('U')*Dagger(UnitaryOperator('U'))",
                                                "HermitianOperator('H')**-1", "Dagger(HermitianOperator('H'))", "UnitaryOperator('U').inverse()", "A.inverse()", "A**-1*A", "Operator('A', 'B', Symbol('t'))", "Operator().label", "UnitaryOperator()", "exp(A)", "Dagger(exp(I*A))"]) + "]",
    ])


# --- control ------------------------------------------------------------------

def poly(r, most=2, names="a b"):
    n = r.randint(0, most)
    terms = [r.choice([scalar(r, names), str(r.randint(1, 5)), str(r.randint(-4, 4))]) + f"*s**{k}" for k in range(n)]
    return " + ".join(terms + [f"s**{n}"])


def tf(r, names="a b"):
    return f"TransferFunction({poly(r, names=names)}, {poly(r, names=names)}, s)"


CTL = "a, b, p = symbols('a b p')\ns = Symbol('s')\n"
ATTRS = ["is_proper", "is_strictly_proper", "is_biproper", "var", "to_expr()", "args", "num_inputs", "is_SISO", "is_StateSpace_object"]


def c_tf(r):
    n = "a b" if r.random() < .6 else "2 3"
    return CTL + f"g = {tf(r, n)}\nreturn [g, str(g), " + r.choice([
        "g.dc_gain()", "g.poles()", "g.zeros()", "g.is_stable()", "g.eval_frequency(I)", "g.expand()", "simplify(g)", "g**2", "g**-1", "g**0", "-g", "g.subs(s, p)", "g.subs(a, 2)", "g.evalf(3)",
        "g.rewrite(StateSpace)", "latex(g)", "pretty(g)", "g + 1", "g*a", "g/2", "1 - g", "g - s", f"g/{tf(r)}", f"g + {tf(r)}", f"g - {tf(r)}", f"g*{tf(r)}", "g.xreplace({s: 2*s})",
        "g.subs({a: 1, b: 0})", *("g." + x for x in ATTRS[:6])]) + "]"


def c_from(r):
    ns = lambda: "[" + ", ".join(r.choice(["a", str(r.randint(-3, 5)), "0"]) for _ in range(r.randint(0, 3))) + "]"  # noqa: E731
    return CTL + "return " + r.choice([
        f"TransferFunction.from_coeff_lists({ns()}, {ns()}, s)", f"TransferFunction.from_zpk({ns()}, {ns()}, {scalar(r)}, s)",
        f"TransferFunction.from_rational_expression({poly(r)} + 1/({poly(r)}), s)", f"TransferFunction.from_rational_expression({r.choice(['a/b', 's/(s + 1)', '3', 'a*s**-2', 's + p'])})",
        f"gbt({tf(r, '2 3')}, a, {scalar(r)})", f"bilinear({tf(r)}, a)", f"forward_diff({tf(r)}, a)", f"backward_diff({tf(r)}, a)",
        f"phase_margin({tf(r, '2 3')})", f"gain_margin({tf(r, '2 3')})"])


def c_net(r):
    g = [tf(r) for _ in range(3)]
    e = r.choice(["Series({}, {}, {})", "Parallel({}, {}, {})", "Series({}, Parallel({}, {}))", "Parallel({}, Series({}, {}))", "Feedback({}, {})", "Feedback({}, {}, 1)", "Feedback({})",
                  "Feedback(Series({}, {}), {})", "Series({}, Feedback({}, {}))", "Series({}, {}, evaluate=True)", "Parallel({}, -{})"]).format(*g)
    fb = ["g.sensitivity", "g.sys1", "g.sys2", "g.sign", "g.doit(cancel=True)", "g.doit(expand=True)", "g.num", "g.den"] if e.startswith("Feedback") else []
    return CTL + f"g = {e}\nreturn [str(g), " + r.choice([
        "g.doit()", "g.rewrite(TransferFunction)", "latex(g)", "pretty(g)", "g.to_expr()", "-g", f"g + {tf(r)}", f"g*{tf(r)}", f"g - {tf(r)}", f"g/{tf(r)}", f"{tf(r)}*g", f"{tf(r)} + g",
        "g.subs(a, 1)", "g.doit().poles()", "repr(g)", *fb, *("g." + x for x in ATTRS)]) + "]"


def c_tfm(r):
    m, n = r.choice([(1, 1), (2, 2), (2, 2), (1, 2), (2, 1)])
    mat = lambda m, n: "TransferFunctionMatrix([" + ", ".join("[" + ", ".join(tf(r) for _ in range(n)) + "]" for _ in range(m)) + "])"  # noqa: E731
    e = r.choice(["g", f"MIMOSeries(g, {mat(r.randint(1, 2), m)})", f"MIMOParallel(g, {mat(m, n)})", f"MIMOFeedback(g, {mat(n, m)})", f"MIMOFeedback(g, {mat(n, m)}, 1)", f"g*{mat(n, 1)}", f"g + {mat(m, n)}", "-g"])
    return CTL + f"g = {mat(m, n)}\nh = {e}\nreturn [str(h), " + r.choice([
        "h.doit()", "h.rewrite(TransferFunctionMatrix)", "latex(h)", "pretty(h)", "h.var", "h.num_inputs", "-h", "g.transpose()", "g[0, 0]", "g[0, :]", "g[:, 0]", "g.elem_poles()", "g.elem_zeros()",
        "g.eval_frequency(2)", "g.expand()", "simplify(g)", "g.evalf(2)", "h.subs(a, 1)", "h.args", "g - g", "h.sensitivity", "TransferFunctionMatrix.from_Matrix(Matrix([[a/s, s]]), s)", "g._expr_mat"]) + "]"


def mtx(r, m, n, names="a b"):
    return f"Matrix({m}, {n}, [" + ", ".join(r.choice([str(r.randint(-3, 3)), "0", scalar(r, names)]) for _ in range(m * n)) + "])"


def c_ss(r):
    n, i, o = r.randint(1, 3), r.randint(1, 2), r.randint(1, 2)
    names = r.choice(["a b", "2 3"])
    sys = lambda i, o: f"StateSpace({mtx(r, n, n, names)}, {mtx(r, n, i, names)}, {mtx(r, o, n, names)}, {mtx(r, o, i, names)})"  # noqa: E731
    e = sys(i, o)
    if r.random() < .15:
        e = r.choice([f"StateSpace({mtx(r, 2, 2)})", f"StateSpace({mtx(r, 2, 2)}, {mtx(r, 2, 1)})", "StateSpace()", f"StateSpace({mtx(r, 2, 2)}, {mtx(r, 1, 2)})", f"StateSpace(D={mtx(r, 1, 2)})"])
    return CTL + f"g = {e}\nreturn [str(g), " + r.choice([
        "g.rewrite(TransferFunction)", "g.shape", "g.num_states", "g.controllability_matrix()", "g.observability_matrix()", "g.is_controllable()", "g.is_observable()", "g.controllable_subspace()",
        "g.observable_subspace()", "latex(g)", "pretty(g)", "-g", "g + 1", f"g + {sys(i, o)}", f"g*{sys(i, i)}", f"g.append({sys(1, 1)})", f"g - {sys(i, o)}", "g*a", "2*g", "g.args", "g.evalf(3)", "repr(g)", "g.subs(a, 1)",
        "g/2"]) + "]"


def c_pid(r):
    ps = ", ".join(r.choice(["a", "1", "2", "0", "b"]) for _ in range(r.randint(0, 5)))
    return CTL + f"g = PIDController({ps})\nreturn [g, str(g), " + r.choice(["g.doit()", "g.kp", "g.kd", "g.tf", "g.num", "g.den", "g.to_expr()", "latex(g)", "repr(g)", "g*g", "g.var", "g.is_proper", "simplify(g)", "g.subs(a, 3)", "-g"]) + "]"


# --- vector ---------------------------------------------------------------------

VEC = ("a, b, c = symbols('a b c')\nt = dynamicsymbols._t\nq, u, w = dynamicsymbols('q u w')\n"
       "N, A, B = ReferenceFrame('N'), ReferenceFrame('A'), ReferenceFrame('B')\n")
ORDERS = "123 231 312 132 213 321 121 131 212 232 313 323".split()


def turn(r, to, by):
    x = lambda: scalar(r, "q u a")  # noqa: E731
    return r.choice([
        f"{to}.orient_axis({by}, {by}.{r.choice('xyz')}, {x()})", f"{to}.orient_body_fixed({by}, ({x()}, {x()}, {x()}), '{r.choice(ORDERS)}')",
        f"{to}.orient_space_fixed({by}, ({x()}, {x()}, {x()}), {r.choice(ORDERS)})", f"{to}.orient_quaternion({by}, dynamicsymbols('e0:4'))",
        f"{to}.orient_axis({by}, {by}.x + {by}.y, q)", f"{to}.orient({by}, 'Axis', [{x()}, {by}.z])", f"{to}.orient_explicit({by}, Matrix([[cos(q), -sin(q), 0], [sin(q), cos(q), 0], [0, 0, 1]]))"]) + "\n"


def vec(r, frames="NAB"):
    return " + ".join(f"{scalar(r, 'q u a b')}*{r.choice(frames)}.{r.choice('xyz')}" for _ in range(r.randint(1, 3)))


def v_frames(r):
    return VEC + turn(r, "A", "N") + turn(r, "B", "A") + f"v = {vec(r)}\nw = {vec(r)}\nreturn [" + r.choice([
        "N.dcm(B)", "B.dcm(N)", "B.ang_vel_in(N)", "A.ang_vel_in(N)", "A.ang_acc_in(N)", "v.dot(w)", "v.cross(w)", "v ^ w", "v & w", "v | w", "v.express(N)", "express(v, A, variables=True)", "v.dt(N)", "v.diff(q, N)", "v.dt(B)",
        "v.magnitude()", "v.normalize()", "v.to_matrix(N)", "sorted(v.free_dynamicsymbols(N), key=str)", "v.separate()", "sorted(v.free_symbols(A), key=str)", "simplify(v)", "v.subs({q: a})", "time_derivative(v, N, 2)", "time_derivative(v, N)", "outer(v, w)", "dot(v, w)",
        "(v | w).dt(N)", "(v | w) & N.x", "N.x ^ (v | w)", "(v | w).to_matrix(N)", "(v | w).express(N)", "v == w", "v + w - v == w", "v*2 - w/3", "v.doit()", "v.applyfunc(lambda e: e**2)", "vlatex(v)", "vsprint(v)", "vsstrrepr(v)", "vsstrrepr(v | w)",
        "vlatex(v.dt(N))", "vsprint(v.dt(N))", "B.partial_velocity(N, u)", "partial_velocity([v, w], [u, a], N)", "get_motion_params(N, position=q*N.x)", "v.diff(u, B, var_in_dcm=False)", "v.xreplace({q: u})", "v.evalf(3)", "v.has(q)", "v.func(v.args) == v",
        "N.x.angle_between(A.x)", "A.z.angle_between(N.x)", "v.is_Vector", "v.args[0][1].name"]) + "]"


def v_frame_new(r):
    return VEC + r.choice([
        f"A = N.orientnew('A', '{r.choice(['Body', 'Space'])}', [q, u, a], '{r.choice(ORDERS)}')\nA2 = N.orientnew('A2', 'DCM', A.dcm(N))\nreturn [A.dcm(N), A2.dcm(N), A2.ang_vel_in(N), A.varlist]",
        f"A = N.orientnew('A', 'Axis', [q, N.{r.choice('xyz')}], indices=['1', '2', '3'], latexs=['a1', 'a2', 'a3'])\nreturn [A['1'], A.x, vlatex(A.x), A.ang_vel_in(N)]",
        f"return kinematic_equations([u, w, a], [q, dynamicsymbols('q2'), dynamicsymbols('q3')], '{r.choice(['Body', 'Space'])}', '{r.choice(ORDERS)}')",
        "return kinematic_equations([u, w, a], dynamicsymbols('e0:4'), 'Quaternion')",
        f"A.set_ang_vel(N, {vec(r, 'NA')})\nreturn [A.ang_vel_in(N), N.ang_vel_in(A), A.ang_acc_in(N)]",
        f"A.set_ang_acc(N, {vec(r, 'NA')})\nreturn [A.ang_acc_in(N), N.ang_acc_in(A)]", "return N.dcm(A)", "return A.ang_vel_in(B)", "A.orient_axis(N, N.x, q)\nN.orient_axis(A, N.x, q)\nreturn N.ang_vel_in(A)",
        "return ReferenceFrame('N', indices=['1', '2'])", "return ReferenceFrame(3)", "return N['w']", "return dynamicsymbols('x y:3', 1)", "return dynamicsymbols('x', level=2, real=True).is_real", "return [N.x == A.x, N == N, N.x != N.y]"])


def v_points(r):
    return (VEC + turn(r, "A", "N") + f"O, P, Q = Point('O'), Point('P'), Point('Q')\nP.set_pos(O, {vec(r, 'NA')})\nQ.set_pos(P, {vec(r, 'NA')})\n" + r.choice([
        f"O.set_vel(N, {vec(r, 'N')})\nreturn [P.v2pt_theory(O, N, A), P.a2pt_theory(O, N, A)]", f"O.set_vel(N, {vec(r, 'N')})\nP.set_vel(A, {vec(r, 'A')})\nreturn [P.v1pt_theory(O, N, A), P.a1pt_theory(O, N, A)]",
        "return [Q.pos_from(O), O.pos_from(Q)]", "O.set_vel(N, 0)\nreturn [P.vel(N), Q.vel(N)]", "O.set_vel(N, u*N.x)\nreturn [P.vel(N), P.acc(N)]", "return P.vel(N)", "return P.pos_from(Point('R'))",
        "O.set_vel(N, u*N.x + a*A.y)\nreturn O.partial_velocity(N, u, w)", f"R = P.locatenew('R', {vec(r, 'NA')})\nreturn [R.pos_from(O), R]", "O.set_acc(N, a*N.x)\nreturn [O.acc(N), O.acc(A)]", "O.set_vel(N, 0)\nreturn Q.partial_velocity(N, q.diff(t))"]))


def v_fields(r):
    f = lambda: r.choice(["N[0]", "N[1]", "N[2]", "A[0]", "a", "N[0]*N[1]", "N[2]**2", "sin(N[0])", "A[1]*N[2]"])  # noqa: E731
    v = " + ".join(f"{f()}*{r.choice('NNA')}.{r.choice('xyz')}" for _ in range(r.randint(1, 3)))
    return VEC + f"A.orient_axis(N, N.{r.choice('xyz')}, {r.choice(['q', 'a'])})\nv = {v}\ns = {f()}*{f()} + {f()}\nO = Point('O')\nP = O.locatenew('P', a*N.x + 2*A.y)\nreturn [" + r.choice([
        "curl(v, N)", "divergence(v, N)", "gradient(s, N)", "is_conservative(v)", "is_solenoidal(v)", "scalar_potential(v, N)", "scalar_potential_difference(s, N, P, O, O)", "scalar_potential(gradient(s, N), N)", "express(s, N)", "express(s, A, variables=True)",
        "express(v, N, variables=True)", "curl(v, A)", "gradient(s, A)", "N.variable_map(A)", "A.variable_map(N)", "scalar_potential_difference(v, N, O, P, O)", "time_derivative(s, N)", "N[0] == A[0]", "N[0].frame", "N[3]" if r.random() < .3 else "N[1]"]) + "]"


# --- mechanics ----------------------------------------------------------------------

MECH = ("m, g, l, k, c = symbols('m g l k c')\nt = dynamicsymbols._t\nq1, q2, u1, u2 = dynamicsymbols('q1 q2 u1 u2')\n"
        "N = ReferenceFrame('N')\nO = Point('O')\nO.set_vel(N, 0)\n")


def m_bodies(r):
    x = lambda: scalar(r, "q1 q2 l")  # noqa: E731
    ax = r.choice("xyz")
    return (MECH + f"A = N.orientnew('A', 'Axis', [q1, N.{ax}])\nP = O.locatenew('P', {x()}*N.x + {x()}*A.y)\nP.set_vel(N, P.pos_from(O).dt(N))\n"
            f"I0 = inertia(A, {scalar(r, 'm l')}, 1, m{r.choice(['', ', 1', ', 1, 2, 3'])})\nB = RigidBody('B', P, A, m, (I0, P))\npa = Particle('pa', P, k)\nB.potential_energy = m*g*q2\npa.potential_energy = {x()}\nreturn [" + r.choice([
                "B.kinetic_energy(N)", "pa.kinetic_energy(N)", "B.linear_momentum(N)", "B.angular_momentum(O, N)", "pa.angular_momentum(O, N)", "pa.linear_momentum(N)", "kinetic_energy(N, B, pa)", "potential_energy(B, pa)", "Lagrangian(N, B, pa)",
                "angular_momentum(O, N, B, pa)", "linear_momentum(N, B, pa)", "B.parallel_axis(O)", "pa.parallel_axis(O)", "B.central_inertia", "center_of_mass(O, B, pa)", "pa.parallel_axis(O, A)", "inertia_of_point_mass(m, P.pos_from(O), N)", "B.inertia[0].to_matrix(A)",
                "sorted(find_dynamicsymbols(B.kinetic_energy(N)), key=str)", "sorted(find_dynamicsymbols(P.vel(N), exclude=[q1], reference_frame=N), key=str)", "msubs(P.vel(N), {q1.diff(t): u1, q2: 0})", "msubs(B.kinetic_energy(N), {q1: 0}, smart=True)", "gravity(g*N.y, B, pa)", "str(B)", "repr(pa)",
                "Inertia.from_inertia_scalars(O, N, 1, 2, m)", "Inertia(I0, P)", "inertia(A, 1, 2)", "RigidBody('R').inertia", "Particle('R').masscenter", "RigidBody('R', mass=3).central_inertia"]) + "]")


def m_paths(r):
    x = lambda: scalar(r, "q1 q2 l", "1 2 3")  # noqa: E731
    w = r.random()
    head = MECH + f"P, Q, R = Point('P'), Point('Q'), Point('R')\nP.set_pos(O, {x()}*N.x)\nQ.set_pos(O, {x()}*N.x + {x()}*N.y)\nR.set_pos(O, {x()}*N.z)\n"
    if w < .35:
        return head + f"p = {r.choice(['LinearPathway(P, Q)', 'ObstacleSetPathway(P, R, Q)', 'LinearPathway(O, Q)', 'ObstacleSetPathway(P, Q)', 'LinearPathway(P)'])}\nreturn [p.length, " + r.choice([
            "p.extension_velocity", "p.to_loads(k)", "p.attachments", "repr(p)", "p.to_loads(k*q1)"]) + "]"
    act = r.choice(["LinearSpring(k, p)", "LinearSpring(k, p, equilibrium_length=l)", "LinearDamper(c, p)", "ForceActuator(m*g, p)", "DuffingSpring(k, c, p, l)", "LinearSpring(0, p)"])
    if w < .7:
        return head + f"p = LinearPathway({r.choice(['O, Q', 'P, Q', 'O, P'])})\na = {act}\nreturn [a.force, " + r.choice(["a.to_loads()", "repr(a)", "a.pathway", "a.force.diff(q1)", "a.force.subs(q1, 1)"]) + "]"
    if w < .8:
        return head + ("A = N.orientnew('A', 'Axis', [q1, N.z])\n" + r.choice([
            "a = TorqueActuator(k*q1, N.z, A, N)\nreturn [a.torque, a.to_loads(), repr(a), a.axis]", "a = TorqueActuator(k, N.z, A)\nreturn [a.to_loads(), a.reaction_frame]",
            "a = CoulombKineticFriction(c, m*g, LinearPathway(O, Q), v_s=k, sigma=l, mu_s=2)\nreturn [a.force, repr(a)]", "a = CoulombKineticFriction(c, m*g, LinearPathway(O, Q))\nreturn [a.force, a.to_loads(), repr(a)]"]))
    s = r.choice(["WrappingSphere(l, O)", "WrappingCylinder(l, O, N.z)", "WrappingCylinder(l, O, N.x)"])
    y = r.choice(["O.locatenew('P1', l*N.x)", "O.locatenew('P1', l*(cos(q1)*N.x + sin(q1)*N.y))", "O.locatenew('P1', l*N.y)"])
    z = r.choice(["O.locatenew('P2', l*N.y)", "O.locatenew('P2', -l*N.y)", "O.locatenew('P2', l*N.x)", "O.locatenew('P2', l*(cos(q2)*N.x + sin(q2)*N.y))"])
    return MECH.replace("'m g l k c'", "'m g l k c', positive=True") + f"s = {s}\nP1 = {y}\nP2 = {z}\nreturn [s, " + r.choice(["s.geodesic_length(P1, P2)", "s.point_on_surface(P1)", "s.geodesic_end_vectors(P1, P2)", "WrappingPathway(P1, P2, s).length", "WrappingPathway(P1, P2, s).to_loads(k)", "WrappingPathway(P1, P2, s).extension_velocity"]) + "]"


def m_joints(r):
    j = r.choice(["PinJoint", "PrismaticJoint", "CylindricalJoint", "PlanarJoint", "SphericalJoint", "WeldJoint", "PinJoint", "PrismaticJoint"])
    kw = []
    if j not in ("SphericalJoint", "PlanarJoint", "WeldJoint") and r.random() < .6:
        kw.append(f"joint_axis=P.{r.choice('xyz')}")
    if r.random() < .5:
        kw.append(f"parent_point={scalar(r, 'l')}*P.{r.choice('xyz')}")
    if r.random() < .5:
        kw.append(f"child_point={scalar(r, 'l')}*C.{r.choice('xyz')}")
    if r.random() < .3 and j != "PlanarJoint":
        kw.append(f"{r.choice(['parent', 'child'])}_interframe={r.choice(['P', 'C'])}.{r.choice('xyz')}")
    if r.random() < .3 and j in ("PinJoint", "PrismaticJoint"):
        kw += ["coordinates=q1", "speeds=u1"]
    if j == "SphericalJoint" and r.random() < .5:
        kw += [f"rot_type='{r.choice(['BODY', 'SPACE'])}'", f"amounts=(q1, q2, dynamicsymbols('q3'))", f"rot_order={r.choice(ORDERS)}"]
    return (MECH + f"pb, cb = RigidBody('P'), RigidBody('C')\nP, C = pb.frame, cb.frame\nj = {j}('J', pb, cb{''.join(', ' + x for x in kw)})\nreturn [j.coordinates, j.speeds, j.kdes, " + r.choice([
        "C.dcm(P)", "C.ang_vel_in(P)", "cb.masscenter.vel(P)", "cb.masscenter.pos_from(pb.masscenter)", "j.child_point.vel(P)", "j.parent_interframe.dcm(P)", "repr(j)", "cb.masscenter.vel(C)", "j.child_interframe.dcm(C)", "j.parent_point.pos_from(pb.masscenter)"]) + "]")


def m_eoms(r):
    load = r.choice(["(P, m*g*N.y)", "(P, -k*q1*N.x)", "(P, -c*u1*N.x + m*g*N.x)"])
    joint = r.choice(["PrismaticJoint('J', w, b, coordinates=q1, speeds=u1, joint_axis=w.x)", "PinJoint('J', w, b, coordinates=q1, speeds=u1, child_point=-l*b.y, joint_axis=w.z)"])
    if r.random() < .5:
        return (MECH + f"w, b = RigidBody('w'), RigidBody('b', mass=m)\n"
                + f"j = {joint}".replace("w.x", "w.frame.x").replace("w.z", "w.frame.z").replace("b.y", "b.frame.y")
                + "\ns = System.from_newtonian(w)\ns.add_joints(j)\n" + r.choice(["s.apply_uniform_gravity(-g*s.y)\n", "s.add_loads(Force(b.masscenter, -k*q1*s.x))\n", ""]) + "e = s.form_eoms()\nreturn [e, " + r.choice(["s.mass_matrix", "s.forcing", "s.mass_matrix_full", "s.forcing_full", "s.rhs()", "s.q", "s.kdes", "s.bodies", "s.validate_system()", "s.loads"]) + "]")
    if r.random() < .5:
        return (MECH + "P = O.locatenew('P', q1*N.x)\nP.set_vel(N, u1*N.x)\npa = Particle('pa', P, m)\nkm = KanesMethod(N, [q1], [u1], [q1.diff(t) - u1])\n"
                f"fr, frs = km.kanes_equations([pa], [{load}])\nreturn [fr, frs, " + r.choice(["km.rhs()", "km.mass_matrix_full", "km.forcing_full", "km.to_linearizer().linearize(A_and_B=True, op_point={q1: 0, u1: 0})", "km.linearize(A_and_B=True)", "km.kindiffdict()", "km.mass_matrix_kin"]) + "]")
    return (MECH + "P = O.locatenew('P', q1*N.x + " + scalar(r, "q2 l") + "*N.y)\nP.set_vel(N, P.pos_from(O).dt(N))\npa = Particle('pa', P, m)\npa.potential_energy = " + scalar(r, "q1 q2 k") + "\nL = Lagrangian(N, pa)\n"
            f"lm = LagrangesMethod(L, [q1, q2], forcelist=[{load}], frame=N)\ne = lm.form_lagranges_equations()\nreturn [e, ".replace("u1*", "q2.diff(t)*") + r.choice(["lm.mass_matrix", "lm.forcing", "lm.mass_matrix_full", "lm.forcing_full", "lm.rhs()", "lm.q", "lm.u"]) + "]")


# --- the small packages ---------------------------------------------------------------

def s_beam(r):
    e = "b = Beam(" + r.choice(["10", "l"]) + ", E, I0)\n"
    n = e.startswith("b = Beam(10")
    for _ in range(r.randint(1, 3)):
        e += f"b.apply_load({r.choice(['P', '-5', '8', 'w'])}, {r.choice(['0', '2', '5', '10'] if n else ['0', 'l/2', 'l'])}, {r.choice([-1, -1, -2, 0, 1])}{r.choice(['', ', end=8']) if n else ''})\n"
    if n and r.random() < .8:
        e = e.replace("-1, end=8", "-1").replace("-2, end=8", "-2")
        e += f"b.apply_load(R1, 0, -1)\nb.apply_load(R2, 10, -1)\nb.bc_deflection = [(0, 0), (10, 0)]\nb.solve_for_reaction_loads(R1, R2)\n"
    return ("E, I0, P, w, l, R1, R2, x = symbols('E I0 P w l R1 R2 x')\n" + e + "return [b.load, " + r.choice([
        "b.shear_force()", "b.bending_moment()", "b.slope()", "b.deflection()", "b.reaction_loads", "b.max_shear_force()", "b.max_bmoment()", "b.point_cflexure()", "b.shear_stress()", "b.applied_loads", "b.max_deflection()", "str(b)", "b.boundary_conditions"]) + "]")


def s_truss(r):
    load = f"t.apply_load(('C', {r.choice(['P', '10', '7'])}, {r.choice(['0', '270', '45', 'a'])}))\n"
    return ("P, a, l = symbols('P a l')\nt = Truss()\nt.add_node(('A', 0, 0), ('B', " + r.choice(["4", "l"]) + ", 0), ('C', 2, " + r.choice(["2", "3", "l"]) + "))\nt.add_member(('AB', 'A', 'B'), ('AC', 'A', 'C'), ('BC', 'B', 'C'))\n"
            + f"t.apply_support(('A', 'pinned'), ('B', '{r.choice(['roller', 'pinned'])}'))\n" + load + r.choice(["t.solve()\nreturn [t.reaction_loads, t.internal_forces]", "return [t.nodes, t.members, t.loads, t.supports]", "t.remove_member('AB')\nreturn t.members", "t.change_node_label(('A', 'D'))\nreturn [t.nodes, t.members, t.loads]", "t.remove_node('C')\nreturn t.nodes", "t.change_member_label(('AB', 'XY'))\nreturn t.member_lengths", "return t.member_lengths"]))


def s_optics(r):
    x = lambda: scalar(r, "f d n")  # noqa: E731
    m = lambda: r.choice([f"FreeSpace({x()})", f"ThinLens({x()})", f"FlatRefraction({x()}, {x()})", f"CurvedMirror({x()})", f"CurvedRefraction({x()}, n, {x()})", "FlatMirror()", f"RayTransferMatrix(1, {x()}, 0, 1)"])  # noqa: E731
    return "f, d, n, w = symbols('f d n w')\n" + r.choice([
        f"m = {m()}*{m()}\nreturn [m, m.A, m.B, m.C, m.D]", f"g = {m()}*GeometricRay({x()}, {x()})\nreturn [g, g.height, g.angle]", f"g = BeamParameter(530e-9, 1, w={r.choice(['1e-3', 'w'])}, n={r.choice(['1', '2'])})\nreturn [g.q, g.radius, g.w, g.w_0, g.divergence, g.gouy]",
        f"g = FreeSpace({x()})*BeamParameter(530e-9, {r.choice(['1', 'd'])}, w=1e-3)\nreturn [g.q, g.z]", f"return [refraction_angle({x()}, {r.randint(1, 3)}, {r.randint(1, 3)})]", f"return [refraction_angle(pi/{r.randint(3, 9)}, 1, n)]", f"return [refraction_angle(0.{r.randint(1, 9)}, 1.{r.randint(1, 9)}, 1.5)]", f"return [deviation(0.{r.randint(1, 9)}, 1.3, 1.5)]",
        f"return [brewster_angle({x()}, {x()}), critical_angle(1.5, 1.{r.randint(0, 6)})]", f"return [lens_makers_formula(n, 1, {x()}, {x()}), lens_makers_formula(1.5, 1, 10, {r.choice(['-10', 'oo'])}, d=0.{r.randint(1, 9)})]", f"return [mirror_formula(focal_length=f, u={x()})]", f"return [lens_formula(focal_length=f, v={r.choice(['oo', 'd', 'n'])})]", f"return [hyperfocal_distance({x()}, 2, {x()})]", "return [lens_formula(focal_length=f)]",
        f"return [transverse_magnification(d, {x()}), fresnel_coefficients(0.{r.randint(1, 9)}, 1, {r.choice(['2', '1.5'])})]", f"return [waist2rayleigh(w, f, {r.choice(['1', '2', 'n'])}), rayleigh2waist(w, f), gaussian_conj(d, {x()}, f), conjugate_gauss_beams(w, 1, 2, f=f)]", "return [gaussian_conj(oo, d, f), geometric_conj_ab(d, oo), geometric_conj_af(d, f), geometric_conj_bf(d, f)]",
        f"m = Medium('m', {r.choice(['', 'n=n', 'n=2', 'permittivity=f', 'f, d'])})\nreturn [m, m.speed, m.refractive_index, m.permittivity, m.intrinsic_impedance]", f"a = TWave({x()}, {x()}, {r.choice(['0', 'd'])})\nb = TWave(f, {x()})\nreturn [a, a.angular_velocity, a.wavelength, a.speed, a.time_period, a.wavenumber]", "a = TWave(f, d, n)\nreturn [a + a, a.rewrite('" + r.choice(["cos", "sin", "exp", "pde"]) + "')]", "return " + r.choice(["jones_vector(pi/3, pi/5)", "stokes_vector(f, d)", "stokes_vector(f, d, 1, 2)", "jones_2_stokes(jones_vector(0, pi/2))", "linear_polarizer(f)", "phase_retarder(f, d)", "half_wave_retarder(pi/4)", "quarter_wave_retarder(f)", "transmissive_filter(f)", "reflective_filter(1)", "mueller_matrix(linear_polarizer(f))", "polarizing_beam_splitter()"])])


UNITS = "meter kilometer second gram kilogram newton joule hour minute centimeter foot ampere volt ohm kelvin mole pascal degree radian watt inch liter hbar speed_of_light gravitational_constant bit byte kilo milli percent".split()


def s_units(r):
    u = lambda: r.choice(UNITS)  # noqa: E731
    e = "*".join(f"{u()}**{r.choice(['1', '2', '-1', '-2', 'Rational(1, 2)'])}" for _ in range(r.randint(1, 3)))
    return f"x = Symbol('x')\ne = {r.choice(['1', '3', 'x', '2.5'])}*{e}\nreturn [e, " + r.choice([
        f"convert_to(e, [{u()}, {u()}, {u()}])", f"convert_to(e, {u()})", "convert_to(e, [meter, second, kilogram])", "convert_to(e, [meter, second, kilogram, ampere, kelvin])", f"quantity_simplify(e + 2*{e})", "quantity_simplify(e, across_dimensions=True, unit_system='SI')", "check_dimensions(e + e)", f"check_dimensions(e + {u()})",
        "SI.get_dimensional_expr(e)", "Dimension(SI.get_dimensional_expr(e))", "SI.get_dimension_system().get_dimensional_dependencies(SI.get_dimensional_expr(e))", "SI._collect_factor_and_dimension(e)", "str(e)", "latex(e)", "sorted(e.free_symbols, key=str)", "sqrt(e**2)", "e.subs(x, meter)", f"convert_to(e, [{u()}, {u()}], UnitSystem.get_unit_system('{r.choice(['cgs_gauss', 'natural', 'MKSA'])}'))"]) + "]"


def s_secondquant(r):
    ix = {"a": "a b".split(), "i": "i j".split(), "p": "p q r".split()}
    op = lambda: f"{r.choice(['F', 'Fd'])}({r.choice(sum(ix.values(), []))})"  # noqa: E731
    e = "*".join(op() for _ in range(r.randint(1, 4)))
    bos = "*".join(f"{r.choice(['B', 'Bd'])}({r.choice(['0', '1', 'p'])})" for _ in range(r.randint(1, 3)))
    return ("a, b = symbols('a b', above_fermi=True)\ni, j = symbols('i j', below_fermi=True)\np, q, r = symbols('p q r')\n" + r.choice([
        f"e = {e}\nreturn [e, wicks(e), NO({'*'.join(e.split('*')[:2])}), latex(e)]", f"e = {e}\nreturn [wicks(e, keep_only_fully_contracted=True), evaluate_deltas(wicks(e))]", f"return [contraction({op()}, {op()}), Commutator({op()}, {op()}).doit(), Dagger({e})]",
        f"return [KroneckerDelta({r.choice('abijpq')}, {r.choice('abijpq')}), AntiSymmetricTensor('v', ({r.choice('ab')}, {r.choice('pq')}), (i, j)), AntiSymmetricTensor('v', (b, a), (j, i))]", f"return [{bos}, apply_operators({bos}*BKet([{r.randint(0, 3)}, {r.randint(0, 3)}])), Dagger({bos})]", f"return [apply_operators(F({r.randint(1, 3)})*FKet([{r.randint(1, 3)}, 4])), FockStateFermionKet([1, 2]).up(3), FKet([2, 1]), FKet([1, 1])]",
        f"b = VarBosonicBasis({r.randint(1, 4)})\nreturn [b[1] if len(b) > 1 else b[0], b, matrix_rep({r.choice(['B(0)', 'Bd(0)', 'Bd(0)*B(0)'])}, b)]", f"b = FixedBosonicBasis({r.randint(1, 3)}, {r.randint(1, 3)})\nreturn [b, b.index(b.state(0))]", "return [InnerProduct(BBra([1]), BKet([1])), BBra([n]) * BKet([n])]".replace("n]", "p]"), "x = AntiSymmetricTensor('t', (a, b), (i, j))*Fd(a)*F(i)\nreturn [simplify_index_permutations(x - x.subs({a: b, b: a}, simultaneous=True), [PermutationOperator(a, b)]), PermutationOperator(i, j)]",
        f"return substitute_dummies(AntiSymmetricTensor('v', (p, q), (r, i))*{op()})", f"return [Commutator({op()}*{op()}, {op()}).doit()]"]))


def s_small(r):
    n, l, z = r.randint(1, 4), r.randint(0, 3), r.choice(["1", "2", "Z"])
    j = [half(r, 4) for _ in range(3)]
    hs = [r.choice(["0", "1", "2", "Rational(1, 2)", "Rational(3, 2)"]) for _ in range(6)]
    P = lambda: r.choice(["Pauli(1)", "Pauli(2)", "Pauli(3)", "x", "2"])  # noqa: E731
    return "x, r, Z, nu, w = symbols('x r Z nu w', positive=True)\nreturn " + r.choice([
        f"[R_nl({n}, {l}, r, {z}), E_nl({n}, {z})]", f"[Psi_nlm({n}, {min(l, n - 1)}, {r.randint(-1, 1)}, r, x, w, {z})]", f"[E_nl_dirac({n}, {min(l, n - 1)}, {r.choice(['True', 'False'])}, Z)]", f"[E_nl({n})]",
        f"[psi_n({n}, x, 1, w), E_n({n}, w), coherent_state({n}, w)]", f"[wigner_3j({', '.join(a for a, _ in j)}, {', '.join(b for _, b in j)}), clebsch_gordan({j[0][0]}, {j[1][0]}, {j[2][0]}, {j[0][1]}, {j[1][1]}, {j[2][1]})]", f"[wigner_6j({', '.join(hs)}), racah({', '.join(hs)})]", f"[wigner_9j({', '.join(hs)}, 1, 1, 0)]",
        f"[gaunt({l}, {n}, {r.randint(0, 3)}, {r.randint(-l, l)}, {r.randint(-1, 1)}, 0), real_gaunt({l}, {n}, 1, 0, 0, 0)]", f"[dot_rot_grad_Ynm({l}, 0, {n}, 1, x, w)]", f"[wigner_d_small({half(r, 3)[0]}, x)]", f"[wigner_d({half(r, 2)[0]}, x, w, r)]", f"[evaluate_pauli_product({P()}*{P()}*{P()} + {P()}*{P()}), {P()}*{P()}]",
        f"[wavefunction({n}, x), energy({n}, nu, r)]", f"[msigma({r.randint(1, 4)}), mgamma({r.randint(0, 5)}, {r.choice(['True', 'False'])}), pat_matrix(x, 1, 2, {n}), mdft({n})]"])


def s_biomech(r):
    c = r.choice(["TendonForceLengthDeGroote2016", "TendonForceLengthInverseDeGroote2016", "FiberForceLengthPassiveDeGroote2016", "FiberForceLengthPassiveInverseDeGroote2016", "FiberForceLengthActiveDeGroote2016", "FiberForceVelocityDeGroote2016", "FiberForceVelocityInverseDeGroote2016"])
    return f"x, y = symbols('x y')\nf = {c}.with_defaults({r.choice(['x', '2*x', 'Rational(1, 2)', '1.5', 'x + y'])})\nreturn [str(f), " + r.choice(["f.doit()", "f.doit(deep=False, evaluate=False)", "f.diff(x)", "f.inverse()", "latex(f)", "f.args", "f.subs(x, 1).evalf()", "f.fdiff()", "ccode(f)", "f.doit().subs(x, 0.5)"]) + "]"


def s_activation(r):
    return "x = Symbol('x')\na = " + r.choice(["ZerothOrderActivation('n')", "FirstOrderActivationDeGroote2016('n')", "FirstOrderActivationDeGroote2016.with_defaults('n')", f"FirstOrderActivationDeGroote2016('n', activation_time_constant={r.choice(['x', '0.1', '2'])})"]) + "\nreturn [" + r.choice(["a.rhs()", "a.M", "a.F", "a.x", "a.r", "a.p", "a.constants", "a.order", "repr(a)", "a.activation", "a.excitation", "a.state_vars"]) + "]"


QUANTUM = ["sympy.physics.quantum", *("sympy.physics.quantum." + m for m in
           "anticommutator commutator dagger operator state innerproduct tensorproduct qapply represent gate qubit qft spin cg boson fermion pauli operatorordering "
           "density hilbert cartesian identitysearch circuitutils grover shor piab qasm operatorset trace constants qexpr sho1d".split())]
AREAS = {
    "operators": (QUANTUM, [q_commutator, q_brakets, q_tensor, q_misc, q_misc]),
    "circuits": ([*QUANTUM, "sympy.physics.quantum.gate"], [q_gates, q_gates, q_gate_parts, q_qubits, q_qft, q_density, q_search]),
    "spin": (QUANTUM, [q_spin, q_spin, q_couple, q_cg]),
    "states": ([*QUANTUM, "sympy.physics.quantum.cartesian"], [q_boson, q_pauli, q_hilbert, q_sho, q_cartesian, q_diffop]),
    "control": (["sympy.physics.control"], [c_tf, c_tf, c_from, c_net, c_net, c_tfm, c_tfm, c_ss, c_ss, c_pid]),
    "vector": (["sympy.physics.vector"], [v_frames, v_frames, v_frame_new, v_points, v_fields]),
    "mechanics": (["sympy.physics.vector", "sympy.physics.mechanics", "sympy.physics.mechanics.functions", "sympy.physics.mechanics.loads"], [m_bodies, m_paths, m_paths, m_joints, m_joints, m_eoms, m_eoms]),
    "continuum": (["sympy.physics.continuum_mechanics"], [s_beam, s_truss]),
    "optics": (["sympy.physics.optics", "sympy.physics.optics.polarization"], [s_optics, s_optics]),
    "units": (["sympy.physics.units", "sympy.physics.units.systems", "sympy.physics.units.systems.cgs", "sympy.physics.units.util"], [s_units, s_units]),
    "secondquant": (["sympy.physics.secondquant"], [s_secondquant]),
    "small": (["sympy.physics.hydrogen", "sympy.physics.qho_1d", "sympy.physics.wigner", "sympy.physics.paulialgebra", "sympy.physics.pring", "sympy.physics.matrices"], [s_small, s_small]),
    "biomechanics": (["sympy.physics.biomechanics"], [s_biomech, s_activation]),
}
