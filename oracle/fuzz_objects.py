"""Compares rsympy with SymPy on random sessions about objects.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/fuzz_objects.py SEED N [KIND ...]

`fuzz.py` compares single expressions of the namespace of `from sympy import *`;
this makes sessions of several statements with the objects that need more than
that: elements of rings and fields, domain matrices, `Poly` over many domains,
number fields, shapes, transfer functions, beams, optics and quantities. The
first statement of a session whose answer differs is printed with those before
it. See `fuzz.py` for the settings.
"""

import collections
import importlib
import json
import multiprocessing
import multiprocessing.pool
import os
import random
import re
import subprocess
import sys
import types

import fuzz
from fuzz import JOBS, ask_rsympy, ask_sympy, compare

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "suite"))
import codec  # noqa: E402  (of the recorded tests)


class Sessions:
    def __init__(self, seed):
        self.r = random.Random(seed)

    def p(self, *options):
        return self.r.choice(options)

    def chance(self, p):
        return self.r.random() < p

    def many(self, f, lo, hi, sep=", "):
        return sep.join(str(f()) for _ in range(self.r.randint(lo, hi)))

    def some(self, options, n):
        return self.r.sample(options, min(n, len(options)))

    # polynomials ----------------------------------------------------------

    def number(self, dom="ZZ"):
        n = self.r.randint(-9, 9)
        if dom.startswith("QQ") and self.chance(.4):
            return f"QQ({n}, {self.r.randint(1, 7)})"
        return str(n)

    def terms(self, gens, dom, deg=3, most=4):
        def term():
            m = "*".join(f"{g}**{self.r.randint(1, deg)}" for g in gens if self.chance(.6))
            return f"{self.number(dom)}*{m}" if m else f"{gens[0]}*{self.number(dom)}"
        return f"{self.many(term, 1, most, ' + ')} + {self.number(dom)}"

    def product(self, gens, dom, deg=2):
        return "*".join(f"({self.terms(gens, dom, deg, 2)})" for _ in range(self.p(1, 1, 2, 2, 3)))

    def ring(self, kind="ring"):
        gens = self.p("x", "xy", "xy", "xyz")
        dom = self.p("ZZ", "ZZ", "QQ", "QQ", "GF(5)", "GF(7)", "ZZ_I", "QQ_I", "QQ.algebraic_field(sqrt(2))")
        order = self.p("lex", "lex", "grlex", "grevlex")
        names = ", ".join(gens)
        out = [f"R, {names} = {kind}('{names}', {dom}, '{order}')"]
        shared = self.product(gens, dom, 1)
        out.append(f"p = ({self.product(gens, dom)})" + (f"*({shared})" if self.chance(.6) else ""))
        out.append(f"q = ({self.product(gens, dom)})" + (f"*({shared})" if self.chance(.6) else ""))
        return gens, dom, out

    def rings(self):
        gens, dom, out = self.ring()
        g, n = self.p(*gens), self.r.randint(0, 4)
        steps = [
            "p", "q", "p + q", "p - q", "p*q", f"p**{n}", "p.gcd(q)", "p.lcm(q)", "p.cofactors(q)", "p.cancel(q)", "p.div(q)", "p.rem(q)",
            "divmod(p, q)", "p // q", "p % q", "p.div([q, " + g + "])", f"p.diff({g})", f"p.degree({g})", "p.degrees()", "p.tail_degrees()",
            "p.LC", "p.LM", "p.LT", "p.EC", "p.TC", "p.TM", "p.leading_expv()", "p.leading_term()", "p.monic()", "p.primitive()", "p.content()",
            "p.terms()", "p.monoms()", "p.coeffs()", "p.listterms()", "sorted(p.keys())", "p.as_expr()", "p.sqf_list()", "p.factor_list()", "p.sqf_part()", "p.is_squarefree",
            "p.is_irreducible", f"p.evaluate({g}, {n})", f"p.subs({g}, {n})", f"p.compose({g}, q)", f"p.coeff({g})", "p.coeff(1)", "p.const()", "p.max_norm()", "p.l1_norm()",
            "p.clear_denoms()", "p.is_ground", "p.is_monomial", "p.is_term", "p.is_monic", "p.is_primitive", "p.is_linear", "p.is_quadratic", "p.is_homogeneous" if False else "p.is_zero",
            "p.is_negative", "p.is_positive", f"p.drop({g})", f"p.trunc_ground({n + 2})", f"p.quo_ground({n + 1})", f"p.mul_ground({n})", f"p.mul_monom({tuple(self.r.randint(0, 2) for _ in gens)})",
            "p == q", "p < q", "p > q", f"p.set_ring({'QQ' if dom == 'ZZ' else 'ZZ'}[{','.join(gens)}].ring)", "p.str(repr, None, None, None)" if False else "len(p)", "p.square()", "p.sort_key()", "R.domain", "R",
            f"p.imul_num({n})", f"R.from_expr({self.terms('xy', 'ZZ')})", f"p.shift({n})", f"p.resultant(q)", f"p.discriminant()", "p.subresultants(q)", "p.gcdex(q)", "p.decompose()", "p.sturm()",
            f"p.pdiv(q)", "p.prem(q)", "p.half_gcdex(q)", f"p.coeff_wrt({g}, {n})", "p.symmetrize()", "p.gff_list()", "p.norm()", "R.is_univariate", "p/3", "p/q",
        ]
        return out + self.some(steps, 7)

    def fields(self):
        gens, dom, out = self.ring("field")
        g, n = self.p(*gens), self.r.randint(0, 4)
        steps = ["p/q", "p*q", "p + q", "p - q", "q/p", f"(p/q)**{n}", f"(p/q)**-{n}", "(p/q).numer", "(p/q).denom", f"(p/q).diff({g})", "(p/q).as_expr()", "1/q + 1/p", "p/q + q/p",
                 f"(p/q).evaluate({g}, {n})", f"(p/q).subs({g}, {n})", f"(p/q).compose({g}, q)", "p/q == q/p", "p/q < q/p", "R", "R.domain", "R.to_domain()", "R.to_ring()", "(p/q).sort_key()",
                 "R(3)/p", f"R.from_expr(({self.terms('xy', 'ZZ')})/({self.terms('xy', 'ZZ')}))", "-(p/q)", "(p/q).to_poly()", f"(p/q) + {n}", f"{n + 1} / (p/q)", f"p/{n + 1}"]
        return out + self.some(steps, 6)

    def domain(self):
        return self.p("ZZ", "QQ", "QQ", "GF(7)", "ZZ[y]", "QQ[y]", "QQ_I", "ZZ_I", "QQ.algebraic_field(sqrt(2))", "ZZ.frac_field(y)", "RR", "EX", "GF(2)", "QQ.algebraic_field(I)", "CC", "QQ.frac_field(y)")

    def coeff(self, dom):
        n = self.r.randint(-6, 6)
        if "y" in dom and self.chance(.5):
            return self.p("y", "2*y", "y**2", "(y + 1)", "(y - 3)", "-y")
        if "sqrt(2)" in dom and self.chance(.5):
            return self.p("sqrt(2)", "(1 + sqrt(2))", "3*sqrt(2)")
        if ("_I" in dom or "(I)" in dom or dom == "CC") and self.chance(.5):
            return self.p("I", "(2 + I)", "-3*I")
        if dom in ("RR", "CC") and self.chance(.5):
            return self.p("0.5", "1.25", "-2.0", "3.1")
        if dom == "EX" and self.chance(.5):
            return self.p("sin(y)", "pi", "sqrt(y)", "exp(y)")
        if "QQ" in dom and self.chance(.3):
            return f"Rational({n}, {self.r.randint(1, 5)})"
        return str(n)

    def upoly(self, dom, deg=3):
        n = self.r.randint(1, deg)
        return " + ".join(f"{self.coeff(dom)}*x**{i}" for i in range(n, 0, -1)) + f" + {self.coeff(dom)}"

    def polys(self):
        dom, n = self.domain(), self.r.randint(0, 4)
        shared = f"({self.upoly(dom, 1)})" if self.chance(.6) else "1"
        out = [f"p = Poly(({self.upoly(dom)})*{shared}, x, domain={dom})", f"q = Poly(({self.upoly(dom)})*{shared}, x, domain={dom})"]
        steps = ["p", "q", "p + q", "p*q", "p - q", f"p**{n}", "p.gcd(q)", "p.lcm(q)", "p.cofactors(q)", "p.cancel(q)", "p.div(q)", "p.rem(q)", "p.quo(q)", "p.pdiv(q)", "p.prem(q)", "p.invert(q)",
                 "p.gcdex(q)", "p.half_gcdex(q)", "p.resultant(q)", "p.discriminant()", "p.subresultants(q)", "p.sqf_list()", "p.sqf_part()", "p.factor_list()", "p.is_sqf", "p.is_irreducible",
                 "p.monic()", "p.primitive()", "p.content()", "p.clear_denoms()", "p.diff()", "p.integrate()", f"p.eval({n})", f"p({n})", "p.compose(q)", "p.decompose()", f"p.shift({n})", "p.sturm()",
                 "p.real_roots()", "p.nroots(n=8)", "p.count_roots()", "p.intervals()", "p.refine_root(0, 1)", "p.all_coeffs()", "p.coeffs()", "p.terms()", "p.degree()", "p.LC()", "p.TC()", "p.EC()", "p.max_norm()",
                 "p.l1_norm()", "p.to_ring()", "p.to_field()", "p.to_exact()", "p.retract()", "p.rep", "p.as_expr()", "p == q", "p.free_symbols", "p.free_symbols_in_domain", "p.is_cyclotomic", "p.gff_list()", "p.norm()",
                 "p.unify(q)", "p.set_domain(EX)", "p.set_modulus(5)", "p.trunc(3)", "p.reverse()" if False else "p.revert(3)", f"p.slice(0, {n})", "p.has_only_gens(x)", "p.inject()", "p.eject(x)", "p.lift()", "p.dispersion()",
                 "p.dispersionset(q)", "p.root(0)", "p.ground_roots()", f"p.nth({n})", f"p.nth_power_roots_poly({max(n, 1)})", "p.same_root(1, 2)", "p.deflate()", "p.terms_gcd()", "p.exclude()", "p.homogenize(z)", "p.replace(x, z)",
                 "p.cauchy_upper_bound()", "p.cauchy_lower_bound()", "p.mignotte_sep_bound_squared()", "p.is_monic", "p.is_primitive", "p.is_linear", "p.length()", "p.per(q.rep)", "p.transform(q, q)", "p.galois_group()", "-p", "p + x", "p*y",
                 f"p.quo_ground({n + 1})", "roots(p)", "p.all_roots()", "p.all_roots(radicals=False)", "p.hurwitz_conditions()" if False else "p.which_all_roots([1, 2])" if False else "p.is_zero", "p.make_monic_over_integers_by_scaling_roots()"]
        return out + self.some(steps, 7)

    def matrices(self):
        dom = self.p("ZZ", "ZZ", "QQ", "QQ", "GF(7)", "QQ[y]", "QQ.frac_field(y)", "QQ_I", "ZZ_I", "QQ.algebraic_field(sqrt(2))", "EX")
        n, m = self.p((2, 2), (3, 3), (3, 3), (2, 3), (3, 2), (4, 4), (1, 3))

        def matrix(n, m):
            rows = [[self.coeff(dom) if self.chance(.8) else "0" for _ in range(m)] for _ in range(n)]
            if n > 1 and self.chance(.3):
                rows[-1] = rows[0]
            text = ", ".join(f"[{', '.join(r)}]" for r in rows)
            return f"DomainMatrix.from_Matrix(Matrix([{text}])).convert_to({dom})" + self.p("", ".to_dense()", ".to_sparse()")
        out = [f"A = {matrix(n, m)}", f"B = {matrix(n, m)}", f"C = {matrix(m, n)}"]
        k = self.r.randint(0, 3)
        steps = ["A", "A + B", "A - B", "A*C", f"{k}*A", f"A**{k}", "A.det()", "A.inv()", "A.inv_den()", "A.rref()", "A.rref_den()", "A.rank()", "A.nullspace()", "A.rowspace()", "A.columnspace()", "A.charpoly()", "A.lu()",
                 "A.lu_solve(B)", "A.adjugate()", "A.adj_det()", "A.transpose()", "A.to_Matrix()", "A.to_field()", "A.to_field().rref()", "A.to_field().inv()", "A.to_field().lu()", "A.to_field().nullspace()", "A.hstack(B)", "A.vstack(B)", "A.is_upper", "A.is_lower",
                 "A.is_diagonal", "A.is_zero_matrix", "A == B", "A.to_list()", "A.to_dok()", "A.to_list_flat()", "A.iter_values()" if False else "A.nnz()", "A.primitive()", "A.content()", "A.clear_denoms()", "A.cancel_denom(A.domain.from_sympy(Integer(2)))",
                 "A.scc()", "A.diagonal()", "A.charpoly_factor_list()", "A.charpoly_berk()", "A.fflu()", "A.gram()" if False else "A.shape", "A.lll()", "A.lll_transform()", "smith_normal_form(A)", "hermite_normal_form(A)", "invariant_factors(A)", "A.extract([0], [0, 1])",
                 "A.extract_slice(slice(0, 1), slice(0, 2))", "A[0, 0]", "A[0, 1]", "A[0:1, 0:2]", "A.applyfunc(lambda e: e*e)", "A.unify(B)", "A.qr()", "A.to_field().qr()", "A.nullspace_from_rref()", "A.solve_den(C)", "A.solve_den_charpoly(C)", "A.eval_poly([1, 2])" if False else "A.nullspace(divide_last=True)",
                 "A.with_domain" if False else "A.mul_elementwise(B)" if False else "A.is_square", "A.trace()", "DomainMatrix.diag([ZZ(1), ZZ(2)], ZZ)", "DomainMatrix.eye(2, QQ)", "A.to_dfm_or_ddm()", "A.choose_domain()"]
        return out + self.some(steps, 7)

    def numbers(self):
        gen = self.p("sqrt(2)", "sqrt(3)", "I", "sqrt(5)", "cbrt(2)", "sqrt(2) + sqrt(3)", "sqrt(-3)", "exp(2*I*pi/5)", "sqrt(1 + sqrt(2))", "GoldenRatio", "root(5, 4)", "sqrt(2) + I")
        out = [f"K = QQ.algebraic_field({gen})", f"a = AlgebraicNumber({gen})", f"b = AlgebraicNumber({gen}, [{self.many(lambda: self.r.randint(-4, 4), 1, 3)}])",
               f"u = K([{self.many(lambda: self.r.randint(-4, 4), 1, 2)}])", f"v = K([{self.r.randint(1, 4)}, {self.r.randint(-4, 4)}])"]
        k = self.r.randint(0, 3)
        steps = ["K", "a", "b", "u", "v", "u*v", "u + v", "u/v", "v/u", f"v**{k}", f"v**-{k}", "K.to_sympy(u*v)", "K.discriminant()", "K.integral_basis()", "K.maximal_order()", "K.primes_above(2)", "K.primes_above(3)", "K.primes_above(5)", "a.minpoly", "b.minpoly", "b.as_expr()", "b.as_poly()",
                 "b.coeffs()", "b.native_coeffs()", "b.to_algebraic_integer()", "a.is_aliased", "b.minpoly_of_element()", "b.to_root()", f"minimal_polynomial({gen} + {k}, x)", f"minimal_polynomial(1/({gen}), x)", f"minimal_polynomial(({gen})**2 + {gen}, x, polys=True)", f"primitive_element([{gen}, sqrt(7)], x)",
                 f"primitive_element([{gen}, I], x, ex=True)", f"to_number_field({gen}, sqrt(2) + sqrt(3))", f"field_isomorphism({gen}, {gen} + 1)", "K.ext", "K.gens", "K.mod", "K.is_negative(u)", "K.numer(u)", "K.denom(u)", "K.galois_group()", f"isolate({gen})", "a + 1", "a*b", "b.evalf(20)", "u == v", "u.to_list()", "K.unify(QQ.algebraic_field(sqrt(7)))"]
        return out + self.some(steps, 6)

    # shapes ---------------------------------------------------------------

    def small(self):
        return self.p("0", "1", "2", "3", "-1", "4", "Rational(1, 2)", "-2", "5", "6", "Rational(-3, 2)", "sqrt(2)" if self.chance(.3) else "7", "a" if self.chance(.3) else "-4")

    def point(self, n=2):
        return f"Point({', '.join(self.small() for _ in range(n))})"

    def shape(self, n=2):
        pt = lambda: self.point(n)
        flat = [f"Circle({pt()}, {self.p(1, 2, 3, 'Rational(5, 2)')})", f"Triangle({pt()}, {pt()}, {pt()})", f"Polygon({pt()}, {pt()}, {pt()}, {pt()})", f"Polygon({pt()}, {pt()}, {pt()}, {pt()}, {pt()})", f"Ellipse({pt()}, {self.p(1, 3, 4)}, {self.p(2, 5, 4)})",
                f"RegularPolygon({pt()}, {self.p(1, 2)}, {self.p(3, 4, 5, 6, 8)})", f"Parabola({pt()}, Line({pt()}, {pt()}))", f"Parabola({pt()}, Line({pt()}, slope=0))", f"Curve(({self.p('t', 't**2', 'cos(t)', '2*t + 1')}, {self.p('t', 't**3', 'sin(t)', '1 - t')}), (t, 0, {self.p(1, 2, 'pi')}))"]
        line = [f"{k}({pt()}, {pt()})" for k in ("Line", "Segment", "Ray")] + [pt()]
        space = [f"Plane({pt()}, {pt()}, {pt()})", f"Plane({pt()}, normal_vector=({self.r.randint(0, 3)}, {self.r.randint(-2, 3)}, 1))"]
        return self.p(*(flat + flat + line if n == 2 else line + space + space))

    def shapes(self):
        n = self.p(2, 2, 3)
        out = [f"s = {self.shape(n)}", f"u = {self.shape(n)}", f"P = {self.point(n)}"]
        line = f"Line({self.point(n)}, {self.point(n)})"
        steps = [f"s.{k}" for k in """area perimeter centroid center slope length midpoint equation() circumcircle incircle angles sides vertices bounds is_convex() perpendicular_bisector() coefficients foci eccentricity orthocenter circumference
            is_right() medians altitudes arbitrary_point() ambient_dimension is_equilateral() is_isosceles() is_scalene() inradius circumradius bisectors() exradii excenters eulerline nine_point_circle medial semilatus_rectum apoapsis periapsis focus_distance major minor hradius vradius evolute() director_circle()
            auxiliary_circle() second_moment_of_area() polar_second_moment_of_area() section_modulus() normal_vector axis_of_symmetry directrix focal_length p_parameter vertex functions limits parameter free_symbols plot_interval() direction points p1 source xdirection direction_ratio direction_cosine
            interior_angle exterior_angle apothem rotation smallest args parameter_value(P,t) first_moment_of_area() spoke unit origin is_zero""".split()]
        steps += ["s", "s", "s.intersection(u)", "u.intersection(s)", "intersection(s, u)", "s.distance(P)", "s.distance(u)", "s.encloses(u)", "s.encloses_point(P)", "s.contains(P)", "P in s", "s.is_similar(u)", "s == u", "s.equals(u)", "s.reflect(" + line + ")",
                  "s.rotate(pi/2)", "s.rotate(pi/3, P)" if n == 2 else "s.translate(1, 2, 3)", "s.scale(2, 3)", "s.scale(2, 2, P)", "s.translate(1, 2)", "s.tangent_lines(P)", "s.normal_lines(P)", "s.is_tangent(u)", "s.projection(P)", "s.projection(u)", "s.parallel_line(P)", "s.perpendicular_line(P)", "s.perpendicular_segment(P)",
                  "s.perpendicular_plane(P)", "s.parallel_plane(P)", "s.angle_between(u)", "s.smallest_angle_between(u)", "s.closing_angle(u)", "s.is_parallel(u)", "s.is_perpendicular(u)", "s.is_coplanar(u)", "s.arbitrary_point('q')", "s.random_point(seed=3)", "s.cut_section(" + line + ")", "s.subs(a, 2)", "are_similar(s, u)", "centroid(s, u)",
                  "idiff(x**2 + y**2 - 4, y, x)", f"convex_hull({', '.join(self.point() for _ in range(5))})", f"closest_points({', '.join(self.point() for _ in range(4))})", "s.polar_second_moment_of_area()", "s.projection_line(u)", "s.integrate_x" if False else "s.boundary" if False else "s.param" if False else "s.is_concyclic(P)" if False else "s.bisectors(u)",
                  "P.taxicab_distance(P*2)", "P.dot(P)", "P.midpoint(P + P)", "s.integrate(x**2*y)" if False else "s.canberra_distance(P)", "s.are_concurrent(u)", "s.are_coplanar(u)", "polytope_integrate(s, x*y)", "polytope_integrate(s, 1)"]
        return out + self.some(steps, 8)

    # physics --------------------------------------------------------------

    def tf(self):
        num = self.p("1", "s", "s + 1", "2", "s - 3", "K", "s**2 + 1", "2*s + 5")
        den = self.p("s + 1", "s**2 + 2*s + 5", "s*(s + 2)", "s**2 + 1", "s + a", "s**3 + 2*s**2 + 3*s + 4", "(s + 1)**2", "s - 1")
        return f"TransferFunction({num}, {den}, s)"

    def control(self):
        out = [f"G = {self.tf()}", f"H = {self.tf()}", f"F = {self.p('Series(G, H)', 'Parallel(G, H)', 'Feedback(G, H)', 'Feedback(G, H, 1)', 'Series(G, H, G)', 'Parallel(G, -H)', 'G', 'G*H + G', 'Feedback(G*H, 1)' if False else 'G + H')}",
               f"M = TransferFunctionMatrix([[G, H], [H, -G]])", f"S = StateSpace(Matrix([[{self.r.randint(-4, 4)}, 1], [{self.r.randint(-4, 4)}, {self.r.randint(-4, 4)}]]), Matrix([{self.r.randint(0, 3)}, 1]), Matrix([[1, {self.r.randint(0, 3)}]]), Matrix([{self.r.randint(0, 2)}]))"]
        steps = [f"F.{k}" for k in "doit() to_expr() rewrite(TransferFunction) var is_proper is_strictly_proper is_biproper args free_symbols poles() zeros() is_stable() dc_gain() expand() simplify() num den subs(s,2) subs(a,2) sys1 sys2 sensitivity sign".split()]
        steps += [f"G.{k}" for k in "poles() zeros() is_stable() dc_gain() expand() eval_frequency(I) eval_frequency(2) is_proper to_standard_form() rewrite(StateSpace) is_strictly_proper is_biproper".split()]
        steps += [f"S.{k}" for k in "is_observable() is_controllable() controllability_matrix() observability_matrix() rewrite(TransferFunction) state_matrix num_states dsolve() is_stable() get_asymptotic_stability_conditions() controllable_subspace() observable_subspace() doit() is_exponentially_stable".split()]
        steps += ["G", "F", "M", "S", "G*H", "G + H", "G - H", "G/H", "-G", "G**2", "G == H", "M.doit()", "M.transpose()", "M.elem_poles()", "M.elem_zeros()", "M + M", "M*M", "M.expand()", "M[0, 1]", "M.eval_frequency(2)", "M.shape", "(M + M).doit()", "(M*M).doit()", "S + S", "S*S", "S.append(S)", "-S", "S.feedback" if False else "S - S",
                  "step_response_numerical_data(G, prec=4, adaptive=False, n=4)", "impulse_response_numerical_data(G, prec=4, adaptive=False, n=4)", "ramp_response_numerical_data(G, prec=4, adaptive=False, n=4)", "pole_zero_numerical_data(G)", "bode_magnitude_numerical_data(G, adaptive=False, n=4)", "gbt(G, a, x)", "bilinear(G, 2)", "forward_diff(G, 2)", "backward_diff(G, 1)", "phase_margin(G)", "gain_margin(G)",
                  "MIMOFeedback(M, M, 1)", "MIMOFeedback(M, M).doit()", "PIDController(K, 1, 2, 0, s)", "PIDController(K, 1, 2, 0, s).doit()", "Series(G, H).doit()", "Parallel(G, H).doit()", "Feedback(G, H).doit()", "Feedback(G, H).sensitivity"]
        return out + self.some(steps, 7)

    def beams(self):
        out = [f"b = Beam({self.p('l', 10, 8)}, E, II)" if self.chance(.5) else f"b = Beam({self.p(8, 10)}, 200, 40)"]
        for _ in range(self.r.randint(1, 3)):
            out.append(f"b.apply_load({self.p('-F', '-8', '6', '-3')}, {self.r.randint(0, 8)}, {self.p(-2, -1, -1, 0, 0, 1)}{self.p('', '', ', end=8')})")
        at = self.p(6, 8)
        if self.chance(.5):
            out += [f"R1, M1 = b.apply_support(0, 'fixed')"]
            unknown = "R1, M1"
        else:
            out += [f"R1 = b.apply_support(0, 'pin')", f"R2 = b.apply_support({at}, 'roller')"]
            unknown = "R1, R2"
        out += [f"b.solve_for_reaction_loads({unknown})"]
        steps = [f"b.{k}" for k in "reaction_loads load shear_force() bending_moment() slope() deflection() max_shear_force() max_bmoment() max_deflection() point_cflexure() bc_deflection bc_slope applied_loads shear_stress() length elastic_modulus second_moment variable remove_load(6,0,0) reaction_moments".split()]
        return out + ["b"] + self.some(steps, 7)

    def optics(self):
        out = [f"p = BeamParameter({self.p('530e-9', '1', 'Rational(1, 2)')}, {self.p(1, 2, 'z')}, w={self.p('1e-3', 1, 2)})", f"r = {self.p('FreeSpace(d)', 'FreeSpace(2)', 'ThinLens(f)', 'ThinLens(3)', 'FlatRefraction(1, n)', 'CurvedRefraction(R, 1, 2)', 'FlatMirror()', 'CurvedMirror(R)', 'RayTransferMatrix(1, 2, 3, 4)')}",
               f"q = {self.p('FreeSpace(d)', 'FreeSpace(2)', 'ThinLens(f)', 'ThinLens(3)')}", f"w = TWave({self.p(1, 2, 'A')}, {self.p('f', 3, 'n')}{self.p('', ', phi', ', pi/3')})", f"v = TWave({self.p(1, 2, 'A')}, {self.p('f', 3, 'n')})"]
        a, b, c = (self.p("1", "2", "0", "a", "I", "pi/3", "Rational(1, 2)") for _ in range(3))
        steps = ["p", "p.q", "p.radius", "p.w", "p.w_0", "p.divergence", "p.gouy", "p.waist_approximation_limit", "p.z_r", "r*q", "r*p", "(r*q)*p", "r*GeometricRay(h, theta)", "(r*q).A", "(r*q).C", "r.B", "r.det()", "w", "v", "w + v", "w.amplitude", "w.time_period", "w.wavelength", "w.angular_velocity", "w.wavenumber", "w.speed", "w.phase", "w.rewrite(cos)", "w.rewrite('pde')", "w.equation()", "(w + v).amplitude",
                 f"lens_makers_formula({self.p('n1', '1.33')}, {self.p('n2', '1')}, 10, -10)", f"mirror_formula(focal_length={a}, u={b})", "mirror_formula(focal_length=f, v=x)", f"lens_formula(focal_length=f, u={b})", f"waist2rayleigh({a}, {b})", f"rayleigh2waist({a}, {b})", f"geometric_conj_ab({a}, {b})", f"geometric_conj_af({a}, f)", f"gaussian_conj({a}, {b}, 2)", f"conjugate_gauss_beams(1, 1, 1, f={self.p(1, 2, 'f')})",
                 f"refraction_angle(Ray3D(Point3D(-1, -1, 1), Point3D(0, 0, 0)), {self.p(1, 'n1', '1.33')}, {self.p(1, 2, 'n2')}, plane=Plane(Point3D(0, 0, 0), normal_vector=[0, 0, 1]))", f"deviation({a}, 1, 1.33)", "brewster_angle(1, 1.33)", "critical_angle(1.33, 1)", "fresnel_coefficients(0.3, 1, 2)", "transverse_magnification(30, 15)",
                 f"jones_vector({a}, {b})", f"stokes_vector({a}, {b}, {c}, 1)", f"jones_2_stokes(jones_vector({a}, {b}))", f"linear_polarizer({a})", f"phase_retarder({a}, {b})", f"half_wave_retarder({a})", f"quarter_wave_retarder({a})", f"transmissive_filter({a})", f"reflective_filter({a})", f"mueller_matrix(linear_polarizer({a}))", "polarizing_beam_splitter()",
                 "Medium('m')", "Medium('m', permittivity=2, permeability=3).refractive_index", "Medium('m', n=2).speed", "Medium('m', n=2)", "Medium('m').intrinsic_impedance"]
        return out + self.some(steps, 7)

    UNITS = "meter kilometer second hour gram kilogram newton joule watt pascal volt ampere ohm kelvin mole liter foot inch mile minute day speed_of_light gravitational_constant hbar elementary_charge degree radian bar psi atm hertz coulomb farad tesla weber henry electronvolt planck eV percent bit byte year becquerel candela".split()

    def units(self):
        u = lambda: self.p(*self.UNITS)
        term = lambda: f"{self.p(1, 2, 3, 'Rational(1, 2)', 'x')}*{u()}{self.p('', '', '**2', '**-1')}"
        prod = lambda: "*".join(term() for _ in range(self.p(1, 1, 2, 3)))
        out = [f"q = {prod()}", f"w = {prod()}"]
        steps = ["q", "w", f"convert_to(q, {u()})", f"convert_to(q, [{u()}, {u()}, {u()}])", "convert_to(q, [meter, kilogram, second])", "convert_to(q, [meter, kilogram, second, ampere])", "convert_to(q, [speed_of_light, hbar, electronvolt], natural)", "quantity_simplify(q*w)", "quantity_simplify(q/w)", "quantity_simplify(q, across_dimensions=True, unit_system='SI')", "q/w", "q*w", "q + w", "SI.get_dimensional_expr(q)", "SI._collect_factor_and_dimension(q)",
                 "SI.get_dimension_system().get_dimensional_dependencies(SI.get_dimensional_expr(q))" if False else "SI._collect_factor_and_dimension(q + q)", f"{u()}.scale_factor", f"{u()}.dimension", f"{u()}.abbrev", f"{u()}.is_prefixed", f"kilo*{u()}", f"milli*{u()}", f"{u()} == {u()}", f"find_unit({u()})", "SI._collect_factor_and_dimension(q + w)", f"convert_to({u()}, {u()})", f"check_dimensions(q + w)", "SI.get_dimension_system().get_dimensional_dependencies(force)", "SI.get_dimension_system().is_dimensionless(force/mass)", "q.subs(x, 2)", "q.free_symbols", "(q*w).simplify()", "sqrt(q**2)", "convert_to(q, SI._base_units)" if False else "cgs_gauss.get_units_non_prefixed()" if False else f"convert_to({u()}, statcoulomb, cgs_gauss)"]
        return out + self.some(steps, 7)

    def modules(self):
        gens = self.p("x", "x, y", "x, y")
        f = lambda: self.terms(gens.split(", "), "ZZ", 2, 2)
        k = self.r.randint(0, 3)
        out = [f"R = QQ.old_poly_ring({gens}{self.p('', '', ', order=ilex' if False else '')})", f"I1 = R.ideal({f()}, {f()})", f"I2 = R.ideal({f()})", "F = R.free_module(2)", f"M = F.submodule([{f()}, {f()}], [{f()}, {f()}])", f"N = F.submodule([{f()}, {f()}])", f"h = homomorphism(F, F, [[{f()}, {f()}], [{f()}, {f()}]])"]
        steps = ["I1", "I2", "I1 + I2", "I1*I2", "I1.intersect(I2)", f"I1**{k}", f"I1.contains({f()})", f"I1.reduce_element({f()})", "I1.saturate(I2)" if False else "I1.quotient(I2)" , "I1.subset(I2)", "I2.subset(I1)", "I1.is_whole_ring()", "I1.is_zero()", "I1 == I2", "M", "N", "M + N" if False else "M.union(N)", "M.intersect(N)", "M.syzygy_module()", f"M.contains([{f()}, {f()}])", "M.subset(N)", "N.subset(M)", "M.is_full_module()", f"M.in_terms_of_generators([{f()}, {f()}])" if self.chance(.2) else "M.in_terms_of_generators(M.gens[0])", f"M.reduce_element(F.convert([{f()}, {f()}]))", "F/N", "(F/N).submodule([1, x])", "R/I1", f"(R/I1).convert({f()})",
                 "h", "h.kernel()", "h.image()", "h.is_injective()", "h.is_surjective()", "h.is_isomorphism()", "h.is_zero()", f"h([{f()}, {f()}])", "h*h", "h + h", "h.restrict_domain(N)", "h.quotient_domain(h.kernel())", "I1.radical()" if False else "I1.groebner_fan" if False else "R.is_unit(R.convert(x))", "FiniteExtension(Poly(x**2 - 2, x))", "M.multiply_ideal(I1)", "M.module_quotient(N)", "I1.is_principal()" if False else "F.basis()"]
        return out + self.some(steps, 6)

    # more of the polynomials ------------------------------------------------

    def expansions(self):
        """`ring_series` and Puiseux series"""
        n, k = self.r.randint(2, 6), self.r.randint(2, 4)
        out = ["R, x, y = ring('x, y', QQ)", f"p = x*({self.terms('xy', 'QQ', 2)})", f"q = 1 + x*({self.terms('xy', 'QQ', 2)})", "P, u, v = puiseux_ring('u, v', QQ)",
               f"r = {self.p('u', 'u**QQ(1, 2)', 'u**QQ(-1, 3)')} + {self.number('QQ')}*u**{self.p('QQ(3, 2)', 2, 'QQ(2, 3)')}*v + {self.r.randint(1, 5)}"]
        one = "sin cos tan atan asin sinh cosh tanh atanh exp newton_a cos_sin cosh_sinh asinh cot".split()
        steps = [f"rs_{f}(p, x, {n})" for f in one if f != "newton_a"] + [f"rs_{f}(p, y, {n})" for f in "sin cos tan exp atan tanh".split()]
        steps += [f"rs_log(q, x, {n})", f"rs_series_inversion(q, x, {n})", f"rs_mul(p, q, x, {n})", f"rs_square(q, x, {n})", f"rs_pow(q, {k}, x, {n})", f"rs_pow(q, QQ(1, {k}), x, {n})", f"rs_pow(q, -{k}, x, {n})", f"rs_nth_root(q, {k}, x, {n})", f"rs_trunc(p, x, {n})", f"rs_LambertW(p, x, {n})",
                  f"rs_series_from_list(p, [1, 2, 3, 4], x, {n})", f"rs_diff(p, x)", f"rs_integrate(p, x)", f"rs_subs(q, {{x: p}}, x, {n})", f"rs_series_reversion(x + x**2*({self.terms('y', 'QQ', 1, 1)}), x, {n}, y)", "rs_is_puiseux(p, x)", f"rs_newton(q, x, {n})", f"rs_compose_add(R.from_expr(symbols('x')**2 - 2), R.from_expr(symbols('x')**2 - {k}))",
                  f"rs_series(sin(a)*exp(a + b), a, {n})", f"rs_series(log(1 + a)*cos(b), a, {n})", f"rs_series(tan(a*b)/(1 - a), a, {n})"]
        steps += ["r", "r*r", "r + u", "r - 1", f"r**{k}", "r*v", "r.diff(u)", "r.as_expr()", "r.terms()", "r.monoms()", "r.coeffs()", "u**QQ(1, 3)*r", "r/3", "1/u", "r.is_term", "r.to_dict()", "r == u", "P", "P.gens", "r.poly", "r.ns", "r.LC" if False else "-r"]
        return out + self.some(steps, 7)

    def tools(self):
        """Functions of `polytools` and their neighbours"""
        gens = self.p("x", "xy", "xy", "xyz")
        f, g, h = (re.sub(r"QQ\((-?\d+), (\d+)\)", r"Rational(\1, \2)", self.product(gens, self.p("ZZ", "QQ"), 2)) for _ in range(3))
        s, v, n = ", ".join(gens), self.p(*gens), self.r.randint(0, 3)
        more = self.p("", "", ", extension=sqrt(2)", ", extension=I", ", modulus=5", ", gaussian=True", ", domain=QQ", ", polys=True", ", modulus=7, symmetric=False")
        out = [f"f = {f}", f"g = {g}", f"h = {h}"]
        order = self.p("lex", "grlex", "grevlex")
        steps = [f"factor(f*g{more.replace(', polys=True', '')})", f"factor_list(f*h, {s}{more})", f"sqf_list(f*g*g, {s}{more})", f"sqf(f*g**2)", f"gcd(f*g, f*h{more})", f"lcm(f, g{more})", f"cofactors(f*g, f*h{more})", f"cancel(f*h/(g*h){more.replace(', polys=True', '')})", f"cancel((f*h, g*h))", f"div(f, g, {s}{more})", f"rem(f, g, {s}{more})", f"quo(f*g, g, {s}{more})", f"exquo(expand(f*g), g, {s})", f"exquo(f, g, {s})", f"pdiv(f, g, {v})", f"prem(f, g, {v})",
                 f"resultant(f, g, {v})", f"resultant(f, g, {v}, includePRS=True)", f"subresultants(f, g, {v})", f"discriminant(f, {v})", f"groebner([f, g], {s}, order='{order}')", f"groebner([f, g, h], {s}, order='{order}', method='f5b')", f"reduced(f, [g, h], {s}, order='{order}')", f"groebner([f, g], {s}, order='grevlex').fglm('lex')", f"groebner([f, g], {s}).contains(f*h)", f"is_zero_dimensional([f, g], {s})", f"groebner([f, g], {s}, modulus=7)",
                 f"terms_gcd(expand(f*{v}))", f"Poly(f, {s}{more})", f"Poly(f*g, {v})", f"Poly(f, {s}).as_dict()", f"Poly(f, {s}).monoms(order='{order}')", f"Poly(f, {s}).terms(order='{order}')", f"Poly(f, {s}).LM()", f"Poly(f, {s}).total_degree()", f"Poly(f, {s}).homogeneous_order()", f"Poly(f, {s}).is_homogeneous", f"Poly(f, {s}).reorder({', '.join(gens[::-1])})", f"Poly(f, {s}).diff(({v}, 1))", f"Poly(f, {s}).eval({v}, {n})", f"Poly(f, {s})(*range({len(gens)}))",
                 f"Poly(f, {s}).div(Poly(g, {s}))", f"Poly(f, {s}).inject()", f"Poly(f, {s}).degree_list()", f"Poly(f, {s}).ltrim({v})", f"Poly(f, {s}).integrate({v})", f"symmetrize(f, {s})", f"symmetrize(f, {s}, formal=True)", f"horner(f, wrt={v})", f"degree(f, {v})", f"degree_list(f, {s})", f"LT(f, {s}, order='{order}')", f"primitive(f)", f"content(f)", f"compose(f, g, {v})", f"decompose(f.subs({{x: x, y: 1, z: 2}}), x)", f"gff_list(expand(f.subs({{y: 1, z: 2}})), x)", f"apart(1/(f*g).subs({{y: 1, z: 2}}), x)", f"apart(h/(f*g), x)", f"apart_list(1/(f*g).subs({{y: 1, z: 2}}), x)", f"together(1/f + 1/g)", f"ratsimpmodprime(f/g, [x**2 - 2])" if False else f"together(h/f + x/g)",
                 f"roots(f.subs({{y: 1, z: 2}}), x)", f"roots(f.subs({{y: 1, z: 2}})*x, x, multiple=True)", f"nroots(f.subs({{y: 1, z: 2}}), n=10)", f"real_roots(f.subs({{y: 1, z: 2}}), x)", f"count_roots(f.subs({{y: 1, z: 2}}), 0, 5)", f"intervals(f.subs({{y: 1, z: 2}}))", f"intervals(f.subs({{y: 1, z: 2}}), all=True)", f"invert(f.subs({{y: 1, z: 2}}), x**5 + x + 1)", f"half_gcdex(f.subs({{y: 1, z: 2}}), x**2 + 1, x)", f"poly_from_expr(f, {s})", f"parallel_poly_from_expr([f, g], {s})", f"construct_domain([Rational(1, 2), sqrt(2)], extension=True)", f"viete(x**3 + 2*x + {n}, x)", f"interpolate([1, {n}, 9, 16], x)", f"rational_interpolate([(1, 2), (2, {n}), (3, 7), (4, 9)], 1)",
                 f"cyclotomic_poly({n + 9}, x)", f"swinnerton_dyer_poly(2, x)", f"minimal_polynomial(sqrt({n + 2}) + root({n + 3}, 3), x)", f"jacobi_poly({n}, a, b, x)", f"RootSum(x**3 + x + {n + 1}, Lambda(x, log(x)))", f"RootOf(x**5 + x + {n + 1}, 0)", f"RootOf(x**5 - 3*x + {n + 1}, 2).evalf(12)", f"factor(x**{n + 6} - 1{more.replace(', polys=True', '')})", f"polarify(f)" if False else f"nth_power_roots_poly(x**2 + {n + 1}, {n + 2})", f"dixon" if False else f"random_poly(x, 3, 1, 1)", f"galois_group(x**4 + {n + 1}*x + 1)", f"is_irreducible" if False else f"poly(f*g, {s})", f"to_rational_coeffs(x**2 + sqrt(2)*x + {n})" if False else f"dispersion(x*(x + {n + 1}))"]
        return out + self.some(steps, 7)

    def structures(self):
        """Trusses, cables, arches and bent beams"""
        kind = self.p("Cable", "Truss", "Arch")
        r = self.r.randint
        if kind == "Cable":
            out = [f"c = Cable(('A', 0, {r(5, 12)}), ('B', {r(8, 12)}, {r(5, 12)}))"]
            loads = self.p("d", "p")
            if loads == "d":
                out += ["c.apply_load(0, ('q', 100))" if False else f"c.apply_load(0, {r(5, 90)})", f"c.apply_length({r(25, 40)})" if False else f"c.solve({r(1, 6)}, {r(1, 4)})"]
            else:
                out += [f"c.apply_load(-1, ('Z', {r(1, 3)}, {r(2, 4)}, {r(3, 20)}, 270))", f"c.apply_load(-1, ('X', {r(4, 7)}, {r(1, 4)}, {r(3, 20)}, 270))", "c.solve()"]
            steps = "c.supports c.left_support c.right_support c.loads c.loads_position c.length c.reaction_loads c.tension c.tension_at(3) c.lowest_x_global c.change_support('A',('C',1,9))".split()
        elif kind == "Truss":
            out = ["c = Truss()", f"c.add_node(('A', 0, 0), ('B', {r(2, 6)}, 0), ('C', {r(1, 4)}, {r(2, 4)}))", f"c.add_member(('AB', 'A', 'B'), ('AC', 'A', 'C'), ('BC', 'B', 'C'))", "c.apply_support(('A', 'pinned'), ('B', 'roller'))", f"c.apply_load(('C', {self.p('P', r(5, 20))}, {self.p(270, 180, 0, 45)}))", "c.solve()"]
            steps = "c.nodes c.node_labels c.node_positions c.members c.supports c.loads c.reaction_loads c.internal_forces c.member_lengths c.change_node_label(('A','D')) c.change_member_label(('AB','X')) c.remove_member('AB') c.remove_load(('C',5,0)) c.remove_node('A')".split()
        else:
            half = r(3, 6)
            out = [f"c = Arch((0, 0), ({2 * half}, 0), crown_x={half}, crown_y={r(2, 6)})", f"c.apply_load(0, 'C', start={r(1, 2)}, end={r(3, 5)}, mag=-{r(2, 6)})" if self.chance(.5) else f"c.apply_load(-1, 'C', start={r(1, 5)}, mag={r(3, 15)}, angle={self.p(270, 300)})", f"c.change_support_type(left_support='{self.p('hinge', 'roller')}')", f"c.solve()"]
            steps = "c.get_shape_eqn c.get_loads c.supports c.left_support c.right_support c.reaction_force c.bending_moment_at(2) c.axial_force_at(2) c.shear_force_at(3) c.remove_load('C')".split()
        return out + self.some(steps, 6)

    def muscles(self):
        """Biomechanics: curves, activation and musculotendons"""
        curve = self.p("TendonForceLengthDeGroote2016", "TendonForceLengthInverseDeGroote2016", "FiberForceLengthPassiveDeGroote2016", "FiberForceLengthPassiveInverseDeGroote2016", "FiberForceLengthActiveDeGroote2016", "FiberForceVelocityDeGroote2016", "FiberForceVelocityInverseDeGroote2016")
        n = self.p("x", "x", "1", "Rational(1, 2)", "x**2", "0.7", "2*x + 1")
        out = [f"c = {curve}.with_defaults({n})", f"d = {curve}({n}, *symbols('c0:{ {'FiberForceLengthPassiveDeGroote2016': 2, 'FiberForceLengthPassiveInverseDeGroote2016': 2, 'FiberForceLengthActiveDeGroote2016': 12}.get(curve, 4)}'))", "e = FirstOrderActivationDeGroote2016('m')", "o = ZerothOrderActivation('m')"]
        steps = ["c", "d", "c.doit()", "d.doit()", "c.doit(deep=False, evaluate=False)", "d.diff(x)", "c.diff(x)", "d.args", "d.inverse()", "c.evalf()", "d.subs(x, 1)", "d.free_symbols", "c.func", "ccode(c)", "pycode(d)", "latex(d)", "e.rhs()", "e.excitation", "e.activation", "e.x", "e.r", "e.p", "e.M", "e.F", "e.order", "e.constants", "e.activation_time_constant", "o.rhs()", "o.x", "o.M", "o.order", "e == e", "e", "o", "octave_code(c)", "cxxcode(d)", "FirstOrderActivationDeGroote2016.with_defaults('m').rhs()"]
        return out + self.some(steps, 7)


KINDS = [k for k, f in vars(Sessions).items() if k in "rings fields polys matrices numbers shapes control beams optics units modules expansions tools structures muscles".split()]
HOMES = {
    "polys.rings": "ring", "polys.fields": "field",
    "polys.matrices": "DomainMatrix", "polys.matrices.normalforms": "smith_normal_form hermite_normal_form invariant_factors",
    "polys.agca.homomorphisms": "homomorphism", "polys.agca.extensions": "FiniteExtension",
    "geometry": "closest_points are_similar centroid intersection idiff convex_hull Curve Parabola", "integrals.intpoly": "polytope_integrate",
    "physics.control.lti": "TransferFunction Series Parallel Feedback TransferFunctionMatrix StateSpace MIMOFeedback gbt bilinear forward_diff backward_diff phase_margin gain_margin PIDController",
    "physics.control.control_plots": "step_response_numerical_data impulse_response_numerical_data ramp_response_numerical_data pole_zero_numerical_data bode_magnitude_numerical_data",
    "physics.continuum_mechanics.beam": "Beam", "physics.continuum_mechanics.cable": "Cable", "physics.continuum_mechanics.truss": "Truss", "physics.continuum_mechanics.arch": "Arch",
    "physics.biomechanics": "TendonForceLengthDeGroote2016 TendonForceLengthInverseDeGroote2016 FiberForceLengthPassiveDeGroote2016 FiberForceLengthPassiveInverseDeGroote2016 FiberForceLengthActiveDeGroote2016 FiberForceVelocityDeGroote2016"
    " FiberForceVelocityInverseDeGroote2016 FirstOrderActivationDeGroote2016 ZerothOrderActivation",
    "polys.puiseux": "puiseux_ring", "polys.ring_series": "rs_sin rs_cos rs_tan rs_atan rs_asin rs_sinh rs_cosh rs_tanh rs_atanh rs_exp rs_cos_sin rs_cosh_sinh rs_asinh rs_cot rs_log rs_series_inversion rs_mul rs_square rs_pow rs_nth_root rs_trunc rs_LambertW"
    " rs_series_from_list rs_diff rs_integrate rs_subs rs_series_reversion rs_is_puiseux rs_newton rs_compose_add rs_series",
    "polys.polyfuncs": "rational_interpolate", "polys.specialpolys": "random_poly", "polys.numberfields.galoisgroups": "galois_group", "polys.dispersion": "dispersion", "polys.partfrac": "apart_list", "polys.polytools": "parallel_poly_from_expr poly_from_expr",
    "physics.optics": "BeamParameter FreeSpace ThinLens FlatRefraction CurvedRefraction FlatMirror CurvedMirror RayTransferMatrix GeometricRay TWave lens_makers_formula mirror_formula lens_formula waist2rayleigh rayleigh2waist geometric_conj_ab geometric_conj_af gaussian_conj conjugate_gauss_beams"
    " refraction_angle deviation brewster_angle critical_angle fresnel_coefficients transverse_magnification Medium",
    "physics.optics.polarization": "jones_vector stokes_vector jones_2_stokes linear_polarizer phase_retarder half_wave_retarder quarter_wave_retarder transmissive_filter reflective_filter mueller_matrix polarizing_beam_splitter",
    "physics.units": " ".join(Sessions.UNITS) + " convert_to kilo milli find_unit force mass", "physics.units.definitions.unit_definitions": "statcoulomb",
    "physics.units.util": "quantity_simplify check_dimensions", "physics.units.systems": "SI natural", "physics.units.systems.cgs": "cgs_gauss",
}
HOMES = {name: module for module, names in HOMES.items() for name in names.split()}


def home(name):
    """`class sympy.polys.rings.PolyRing`, the place where it is defined"""
    module = f"sympy.{HOMES[name]}"
    o = getattr(importlib.import_module(module), name)
    if not isinstance(o, type | types.FunctionType):
        return f"sympy {HOMES[name]}.{name}"
    module = o.__module__
    return f"{'class' if isinstance(o, type) else 'function'} {module}.{name}"


def for_rsympy(steps):
    """The steps with the values of the names that are no class or function"""
    def step(s):
        if s[0] == "import" and s[1].startswith("sympy "):
            path, name = s[1].removeprefix("sympy ").split(" as ")
            module, _, name = path.rpartition(".")
            return ["value", name, codec.Codec().encode(getattr(importlib.import_module(f"sympy.{module}"), name))]
        return s
    return [step(s) for s in steps]


def problem(seed, kinds):
    s = Sessions(seed)
    kind = s.p(*kinds)
    lines = getattr(s, kind)()
    code = "\n".join(lines)
    made = set(re.findall(r"(?m)^(\w+) = ", code)) | set(re.findall(r"\w+", " ".join(re.findall(r"(?m)^([\w, ]+) = ", code))))
    words = dict.fromkeys(re.findall(r"(?<![\w'.])[A-Za-z_]\w*", code))
    steps = [["import", "*"]]
    steps += [["import", f"{home(w)} as {w}"] for w in words if w in HOMES and w not in made]
    symbols = [w for w in words if w not in HOMES and w not in made
               and w in "x y z a b s t f n d h l A K R F P II phi theta n1 n2".split()]
    if symbols:
        steps.append(["run", f"{', '.join(symbols)} = symbols('{' '.join(symbols)}')"])
    steps += [["run", line] for line in lines]
    return kind, steps


def make(job):
    kind, steps = problem(*job)
    return kind, steps, ask_sympy(steps)


def difference(steps, want, got):
    """(statements up to the first that differs, what, SymPy's, rsympy's)"""
    code = [s[1] for s in steps if s[0] == "run"]
    for i, w in enumerate(want):
        g = got[i] if isinstance(got, list) and i < len(got) else got if isinstance(got, str) else "no answer"
        if w is None and g is None:
            continue
        if isinstance(g, dict) and "unported" in g:
            d = "unported", g["unported"], None
        elif w and g and not isinstance(g, str):
            d = compare(w, g) if w.keys() | g.keys() <= {*fuzz.TEXTS, "error", "panic"} else None if w == g else ("answer", w, g)
        else:
            d = "answer", w, g
        if d:
            yield i, code[i], d
            if d[0] in ("unported", "answer") and re.match(r"[\w, ]+ = |b\.", code[i]):
                return


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    kinds = sys.argv[3:] or KINDS
    with multiprocessing.Pool(JOBS, maxtasksperchild=100) as pool:
        made = [m for m in pool.imap(make, [(s, kinds) for s in range(seed, seed + count)], chunksize=5) if m[2]]
    with multiprocessing.pool.ThreadPool(JOBS) as pool:
        parts = pool.map(ask_rsympy, [[for_rsympy(m[1]) for m in made[i::JOBS]] for i in range(JOBS)])
    found = []
    for i, part in enumerate(parts):
        for (kind, steps, want), got in zip(made[i::JOBS], part):
            found += [(kind, steps, *d) for d in difference(steps, want, got)]
    # what SymPy itself changes with the hash seed does not count
    again = {}
    sessions = list({json.dumps(f[1]) for f in found})
    for hashes in "12":
        r = subprocess.run([sys.executable, str(fuzz.pathlib.Path(fuzz.__file__).resolve()), "--recheck"], env=dict(os.environ, PYTHONHASHSEED=hashes),
                           text=True, check=True, input=f"[{','.join(sessions)}]", stdout=subprocess.PIPE)
        again[hashes] = dict(zip(sessions, json.loads(r.stdout)))
    total = sum(len(m[2]) for m in made)
    differ, unported, example, changed = 0, collections.Counter(), {}, 0
    wants = {json.dumps(m[1]): m[2] for m in made}
    for kind, steps, i, code, (what, w, g) in found:
        key = json.dumps(steps)
        if any(a[key] is None or i >= len(a[key]) or a[key][i] != json.loads(json.dumps(wants[key][i])) for a in again.values()):
            changed += 1
            if os.environ.get("SHOW_CHANGED"):
                print(f"-- [{kind}] {code}: {str(w)[:200]} | {str(g)[:200]}")
        elif what == "unported":
            unported[kind, w] += 1
            example.setdefault((kind, w), code)
        else:
            differ += 1
            before = [s[1] for s in steps if s[0] == "run"][:i]
            names = set(re.findall(r"\w+", code))
            for line in reversed(before):
                if set(re.findall(r"\w+", line.split("=")[0])) & names:
                    names |= set(re.findall(r"\w+", line))
            before = [b for b in before if set(re.findall(r"\w+", b.split("=")[0])) & names and re.match(r"[\w, ]+ = |b\.", b)]
            print(f"## [{kind}] {what}: {code}\n   " + "\n   ".join(before) + f"\n  sympy {str(w)[:600]}\n  rust  {str(g)[:600]}")
    for (kind, why), n in unported.most_common():
        print(f"{n:6} not ported [{kind}]: {why[:150]}: {example[kind, why][:150]}")
    print(f"{total} statements of {len(made)} sessions compared, {differ} differ, {changed} change with the hash seed, {sum(unported.values())} not ported")


if __name__ == "__main__":
    main()
