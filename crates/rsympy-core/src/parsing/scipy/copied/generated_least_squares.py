# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: optimize/_lsq/common, optimize/_lsq/trf, optimize/_lsq/dogbox, optimize/_lsq/least_squares
import numpy as np
from math import copysign
from numpy.linalg import lstsq
from numpy.linalg import norm
from warnings import warn
from scipy._copied.shared import LinAlgError, LinearOperator, _minpack, _workers_wrapper, array_namespace, aslinearoperator, cho_factor, cho_solve, group_columns, issparse, lsmr, qr, svd
from scipy._copied.util import _call_callback_maybe_halt
from scipy._copied.functions import VectorFunction
from scipy._copied.result import Bounds, OptimizeResult, _wrap_callback


EPS = np.finfo(float).eps


def intersect_trust_region(x, s, Delta):
    a = np.dot(s, s)
    if a == 0:
        raise ValueError('`s` is zero.')
    b = np.dot(x, s)
    c = np.dot(x, x) - Delta ** 2
    if c > 0:
        raise ValueError('`x` is not within the trust region.')
    d = np.sqrt(b * b - a * c)
    q = -(b + copysign(d, b))
    t1 = q / a
    t2 = c / q
    if t1 < t2:
        return (t1, t2)
    else:
        return (t2, t1)


def solve_lsq_trust_region(n, m, uf, s, V, Delta, initial_alpha=None, rtol=0.01, max_iter=10):

    def phi_and_derivative(alpha, suf, s, Delta):
        denom = s ** 2 + alpha
        p_norm = norm(suf / denom)
        phi = p_norm - Delta
        phi_prime = -np.sum(suf ** 2 / denom ** 3) / p_norm
        return (phi, phi_prime)
    suf = s * uf
    if m >= n:
        threshold = EPS * m * s[0]
        full_rank = s[-1] > threshold
    else:
        full_rank = False
    if full_rank:
        p = -V.dot(uf / s)
        if norm(p) <= Delta:
            return (p, 0.0, 0)
    alpha_upper = norm(suf) / Delta
    if full_rank:
        phi, phi_prime = phi_and_derivative(0.0, suf, s, Delta)
        alpha_lower = -phi / phi_prime
    else:
        alpha_lower = 0.0
    if initial_alpha is None or (not full_rank and initial_alpha == 0):
        alpha = max(0.001 * alpha_upper, (alpha_lower * alpha_upper) ** 0.5)
    else:
        alpha = initial_alpha
    for it in range(max_iter):
        if alpha < alpha_lower or alpha > alpha_upper:
            alpha = max(0.001 * alpha_upper, (alpha_lower * alpha_upper) ** 0.5)
        phi, phi_prime = phi_and_derivative(alpha, suf, s, Delta)
        if phi < 0:
            alpha_upper = alpha
        ratio = phi / phi_prime
        alpha_lower = max(alpha_lower, alpha - ratio)
        alpha -= (phi + Delta) * ratio / Delta
        if np.abs(phi) < rtol * Delta:
            break
    p = -V.dot(suf / (s ** 2 + alpha))
    p *= Delta / norm(p)
    return (p, alpha, it + 1)


def solve_trust_region_2d(B, g, Delta):
    try:
        R, lower = cho_factor(B)
        p = -cho_solve((R, lower), g)
        if np.dot(p, p) <= Delta ** 2:
            return (p, True)
    except LinAlgError:
        pass
    a = B[0, 0] * Delta ** 2
    b = B[0, 1] * Delta ** 2
    c = B[1, 1] * Delta ** 2
    d = g[0] * Delta
    f = g[1] * Delta
    coeffs = np.array([-b + d, 2 * (a - c + f), 6 * b, 2 * (-a + c + f), -b - d])
    t = np.roots(coeffs)
    t = np.real(t[np.isreal(t)])
    p = Delta * np.vstack((2 * t / (1 + t ** 2), (1 - t ** 2) / (1 + t ** 2)))
    value = 0.5 * np.sum(p * B.dot(p), axis=0) + np.dot(g, p)
    i = np.argmin(value)
    p = p[:, i]
    return (p, False)


def update_tr_radius(Delta, actual_reduction, predicted_reduction, step_norm, bound_hit):
    if predicted_reduction > 0:
        ratio = actual_reduction / predicted_reduction
    elif predicted_reduction == actual_reduction == 0:
        ratio = 1
    else:
        ratio = 0
    if ratio < 0.25:
        Delta = 0.25 * step_norm
    elif ratio > 0.75 and bound_hit:
        Delta *= 2.0
    return (Delta, ratio)


def build_quadratic_1d(J, g, s, diag=None, s0=None):
    v = J.dot(s)
    a = np.dot(v, v)
    if diag is not None:
        a += np.dot(s * diag, s)
    a *= 0.5
    b = np.dot(g, s)
    if s0 is not None:
        u = J.dot(s0)
        b += np.dot(u, v)
        c = 0.5 * np.dot(u, u) + np.dot(g, s0)
        if diag is not None:
            b += np.dot(s0 * diag, s)
            c += 0.5 * np.dot(s0 * diag, s0)
        return (a, b, c)
    else:
        return (a, b)


def minimize_quadratic_1d(a, b, lb, ub, c=0):
    t = [lb, ub]
    if a != 0:
        extremum = -0.5 * b / a
        if lb < extremum < ub:
            t.append(extremum)
    t = np.asarray(t)
    y = t * (a * t + b) + c
    min_index = np.argmin(y)
    return (t[min_index], y[min_index])


def evaluate_quadratic(J, g, s, diag=None):
    if s.ndim == 1:
        Js = J.dot(s)
        q = np.dot(Js, Js)
        if diag is not None:
            q += np.dot(s * diag, s)
    else:
        Js = J.dot(s.T)
        q = np.sum(Js ** 2, axis=0)
        if diag is not None:
            q += np.sum(diag * s ** 2, axis=1)
    l = np.dot(s, g)
    return 0.5 * q + l


def in_bounds(x, lb, ub):
    return np.all((x >= lb) & (x <= ub))


def step_size_to_bound(x, s, lb, ub):
    non_zero = np.nonzero(s)
    s_non_zero = s[non_zero]
    steps = np.empty_like(x)
    steps.fill(np.inf)
    with np.errstate(over='ignore'):
        steps[non_zero] = np.maximum((lb - x)[non_zero] / s_non_zero, (ub - x)[non_zero] / s_non_zero)
    min_step = np.min(steps)
    return (min_step, np.equal(steps, min_step) * np.sign(s).astype(int))


def find_active_constraints(x, lb, ub, rtol=1e-10):
    active = np.zeros_like(x, dtype=int)
    if rtol == 0:
        active[x <= lb] = -1
        active[x >= ub] = 1
        return active
    lower_dist = x - lb
    upper_dist = ub - x
    lower_threshold = rtol * np.maximum(1, np.abs(lb))
    upper_threshold = rtol * np.maximum(1, np.abs(ub))
    lower_active = np.isfinite(lb) & (lower_dist <= np.minimum(upper_dist, lower_threshold))
    active[lower_active] = -1
    upper_active = np.isfinite(ub) & (upper_dist <= np.minimum(lower_dist, upper_threshold))
    active[upper_active] = 1
    return active


def make_strictly_feasible(x, lb, ub, rstep=1e-10):
    x_new = x.copy()
    active = find_active_constraints(x, lb, ub, rstep)
    lower_mask = np.equal(active, -1)
    upper_mask = np.equal(active, 1)
    if rstep == 0:
        x_new[lower_mask] = np.nextafter(lb[lower_mask], ub[lower_mask])
        x_new[upper_mask] = np.nextafter(ub[upper_mask], lb[upper_mask])
    else:
        x_new[lower_mask] = lb[lower_mask] + rstep * np.maximum(1, np.abs(lb[lower_mask]))
        x_new[upper_mask] = ub[upper_mask] - rstep * np.maximum(1, np.abs(ub[upper_mask]))
    tight_bounds = (x_new < lb) | (x_new > ub)
    x_new[tight_bounds] = 0.5 * (lb[tight_bounds] + ub[tight_bounds])
    return x_new


def CL_scaling_vector(x, g, lb, ub):
    v = np.ones_like(x)
    dv = np.zeros_like(x)
    mask = (g < 0) & np.isfinite(ub)
    v[mask] = ub[mask] - x[mask]
    dv[mask] = -1
    mask = (g > 0) & np.isfinite(lb)
    v[mask] = x[mask] - lb[mask]
    dv[mask] = 1
    return (v, dv)


def reflective_transformation(y, lb, ub):
    if in_bounds(y, lb, ub):
        return (y, np.ones_like(y))
    lb_finite = np.isfinite(lb)
    ub_finite = np.isfinite(ub)
    x = y.copy()
    g_negative = np.zeros_like(y, dtype=bool)
    mask = lb_finite & ~ub_finite
    x[mask] = np.maximum(y[mask], 2 * lb[mask] - y[mask])
    g_negative[mask] = y[mask] < lb[mask]
    mask = ~lb_finite & ub_finite
    x[mask] = np.minimum(y[mask], 2 * ub[mask] - y[mask])
    g_negative[mask] = y[mask] > ub[mask]
    mask = lb_finite & ub_finite
    d = ub - lb
    t = np.remainder(y[mask] - lb[mask], 2 * d[mask])
    x[mask] = lb[mask] + np.minimum(t, 2 * d[mask] - t)
    g_negative[mask] = t > d[mask]
    g = np.ones_like(y)
    g[g_negative] = -1
    return (x, g)


def print_header_nonlinear():
    print('{:^15}{:^15}{:^15}{:^15}{:^15}{:^15}'.format('Iteration', 'Total nfev', 'Cost', 'Cost reduction', 'Step norm', 'Optimality'))


def print_iteration_nonlinear(iteration, nfev, cost, cost_reduction, step_norm, optimality):
    if cost_reduction is None:
        cost_reduction = ' ' * 15
    else:
        cost_reduction = f'{cost_reduction:^15.2e}'
    if step_norm is None:
        step_norm = ' ' * 15
    else:
        step_norm = f'{step_norm:^15.2e}'
    print(f'{iteration:^15}{nfev:^15}{cost:^15.4e}{cost_reduction}{step_norm}{optimality:^15.2e}')


def print_header_linear():
    print('{:^15}{:^15}{:^15}{:^15}{:^15}'.format('Iteration', 'Cost', 'Cost reduction', 'Step norm', 'Optimality'))


def print_iteration_linear(iteration, cost, cost_reduction, step_norm, optimality):
    if cost_reduction is None:
        cost_reduction = ' ' * 15
    else:
        cost_reduction = f'{cost_reduction:^15.2e}'
    if step_norm is None:
        step_norm = ' ' * 15
    else:
        step_norm = f'{step_norm:^15.2e}'
    print(f'{iteration:^15}{cost:^15.4e}{cost_reduction}{step_norm}{optimality:^15.2e}')


def compute_grad(J, f):
    if isinstance(J, LinearOperator):
        return J.rmatvec(f)
    else:
        return J.T.dot(f)


def compute_jac_scale(J, scale_inv_old=None):
    if issparse(J):
        scale_inv = np.asarray(J.power(2).sum(axis=0)).ravel() ** 0.5
    else:
        scale_inv = np.sum(J ** 2, axis=0) ** 0.5
    if scale_inv_old is None:
        scale_inv[scale_inv == 0] = 1
    else:
        scale_inv = np.maximum(scale_inv, scale_inv_old)
    return (1 / scale_inv, scale_inv)


def left_multiplied_operator(J, d):
    J = aslinearoperator(J)

    def matvec(x):
        return d * J.matvec(x)

    def matmat(X):
        return d[:, np.newaxis] * J.matmat(X)

    def rmatvec(x):
        return J.rmatvec(x.ravel() * d)
    return LinearOperator(J.shape, matvec=matvec, matmat=matmat, rmatvec=rmatvec)


def right_multiplied_operator(J, d):
    J = aslinearoperator(J)

    def matvec(x):
        return J.matvec(np.ravel(x) * d)

    def matmat(X):
        return J.matmat(X * d[:, np.newaxis])

    def rmatvec(x):
        return d * J.rmatvec(x)
    return LinearOperator(J.shape, matvec=matvec, matmat=matmat, rmatvec=rmatvec)


def regularized_lsq_operator(J, diag):
    J = aslinearoperator(J)
    m, n = J.shape

    def matvec(x):
        return np.hstack((J.matvec(x), diag * x))

    def rmatvec(x):
        x1 = x[:m]
        x2 = x[m:]
        return J.rmatvec(x1) + diag * x2
    return LinearOperator((m + n, n), matvec=matvec, rmatvec=rmatvec)


def right_multiply(J, d, copy=True):
    if copy and (not isinstance(J, LinearOperator)):
        J = J.copy()
    if issparse(J):
        J.data *= d.take(J.indices, mode='clip')
    elif isinstance(J, LinearOperator):
        J = right_multiplied_operator(J, d)
    else:
        J *= d
    return J


def left_multiply(J, d, copy=True):
    if copy and (not isinstance(J, LinearOperator)):
        J = J.copy()
    if issparse(J):
        J.data *= np.repeat(d, np.diff(J.indptr))
    elif isinstance(J, LinearOperator):
        J = left_multiplied_operator(J, d)
    else:
        J *= d[:, np.newaxis]
    return J


def check_termination(dF, F, dx_norm, x_norm, ratio, ftol, xtol):
    ftol_satisfied = dF < ftol * F and ratio > 0.25
    xtol_satisfied = dx_norm < xtol * (xtol + x_norm)
    if ftol_satisfied and xtol_satisfied:
        return 4
    elif ftol_satisfied:
        return 2
    elif xtol_satisfied:
        return 3
    else:
        return None


def scale_for_robust_loss_function(J, f, rho):
    J_scale = rho[1] + 2 * rho[2] * f ** 2
    J_scale[J_scale < EPS] = EPS
    J_scale **= 0.5
    f *= rho[1] / J_scale
    return (left_multiply(J, J_scale, copy=False), f)


def trf(fun, jac, x0, f0, J0, lb, ub, ftol, xtol, gtol, max_nfev, x_scale, loss_function, tr_solver, tr_options, verbose, callback=None):
    if np.all(lb == -np.inf) and np.all(ub == np.inf):
        return trf_no_bounds(fun, jac, x0, f0, J0, ftol, xtol, gtol, max_nfev, x_scale, loss_function, tr_solver, tr_options, verbose, callback=callback)
    else:
        return trf_bounds(fun, jac, x0, f0, J0, lb, ub, ftol, xtol, gtol, max_nfev, x_scale, loss_function, tr_solver, tr_options, verbose, callback=callback)


def select_step(x, J_h, diag_h, g_h, p, p_h, d, Delta, lb, ub, theta):
    if in_bounds(x + p, lb, ub):
        p_value = evaluate_quadratic(J_h, g_h, p_h, diag=diag_h)
        return (p, p_h, -p_value)
    p_stride, hits = step_size_to_bound(x, p, lb, ub)
    r_h = np.copy(p_h)
    r_h[hits.astype(bool)] *= -1
    r = d * r_h
    p *= p_stride
    p_h *= p_stride
    x_on_bound = x + p
    _, to_tr = intersect_trust_region(p_h, r_h, Delta)
    to_bound, _ = step_size_to_bound(x_on_bound, r, lb, ub)
    r_stride = min(to_bound, to_tr)
    if r_stride > 0:
        r_stride_l = (1 - theta) * p_stride / r_stride
        if r_stride == to_bound:
            r_stride_u = theta * to_bound
        else:
            r_stride_u = to_tr
    else:
        r_stride_l = 0
        r_stride_u = -1
    if r_stride_l <= r_stride_u:
        a, b, c = build_quadratic_1d(J_h, g_h, r_h, s0=p_h, diag=diag_h)
        r_stride, r_value = minimize_quadratic_1d(a, b, r_stride_l, r_stride_u, c=c)
        r_h *= r_stride
        r_h += p_h
        r = r_h * d
    else:
        r_value = np.inf
    p *= theta
    p_h *= theta
    p_value = evaluate_quadratic(J_h, g_h, p_h, diag=diag_h)
    ag_h = -g_h
    ag = d * ag_h
    to_tr = Delta / norm(ag_h)
    to_bound, _ = step_size_to_bound(x, ag, lb, ub)
    if to_bound < to_tr:
        ag_stride = theta * to_bound
    else:
        ag_stride = to_tr
    a, b = build_quadratic_1d(J_h, g_h, ag_h, diag=diag_h)
    ag_stride, ag_value = minimize_quadratic_1d(a, b, 0, ag_stride)
    ag_h *= ag_stride
    ag *= ag_stride
    if p_value < r_value and p_value < ag_value:
        return (p, p_h, -p_value)
    elif r_value < p_value and r_value < ag_value:
        return (r, r_h, -r_value)
    else:
        return (ag, ag_h, -ag_value)


def trf_bounds(fun, jac, x0, f0, J0, lb, ub, ftol, xtol, gtol, max_nfev, x_scale, loss_function, tr_solver, tr_options, verbose, callback=None):
    x = x0.copy()
    f = f0
    f_true = f.copy()
    nfev = 1
    J = J0
    njev = 1
    m, n = J.shape
    if loss_function is not None:
        rho = loss_function(f)
        cost = 0.5 * np.sum(rho[0])
        J, f = scale_for_robust_loss_function(J, f, rho)
    else:
        cost = 0.5 * np.dot(f, f)
    g = compute_grad(J, f)
    jac_scale = isinstance(x_scale, str) and x_scale == 'jac'
    if jac_scale:
        scale, scale_inv = compute_jac_scale(J)
    else:
        scale, scale_inv = (x_scale, 1 / x_scale)
    v, dv = CL_scaling_vector(x, g, lb, ub)
    v[dv != 0] *= scale_inv[dv != 0]
    Delta = norm(x0 * scale_inv / v ** 0.5)
    if Delta == 0:
        Delta = 1.0
    g_norm = norm(g * v, ord=np.inf)
    f_augmented = np.zeros(m + n)
    if tr_solver == 'exact':
        J_augmented = np.empty((m + n, n))
    elif tr_solver == 'lsmr':
        reg_term = 0.0
        regularize = tr_options.pop('regularize', True)
    if max_nfev is None:
        max_nfev = x0.size * 100
    alpha = 0.0
    termination_status = None
    iteration = 0
    step_norm = None
    actual_reduction = None
    if verbose == 2:
        print_header_nonlinear()
    while True:
        v, dv = CL_scaling_vector(x, g, lb, ub)
        g_norm = norm(g * v, ord=np.inf)
        if g_norm < gtol:
            termination_status = 1
        if verbose == 2:
            print_iteration_nonlinear(iteration, nfev, cost, actual_reduction, step_norm, g_norm)
        if termination_status is not None or nfev == max_nfev:
            break
        v[dv != 0] *= scale_inv[dv != 0]
        d = v ** 0.5 * scale
        diag_h = g * dv * scale
        g_h = d * g
        f_augmented[:m] = f
        if tr_solver == 'exact':
            J_augmented[:m] = J * d
            J_h = J_augmented[:m]
            J_augmented[m:] = np.diag(diag_h ** 0.5)
            U, s, V = svd(J_augmented, full_matrices=False)
            V = V.T
            uf = U.T.dot(f_augmented)
        elif tr_solver == 'lsmr':
            J_h = right_multiplied_operator(J, d)
            if regularize:
                a, b = build_quadratic_1d(J_h, g_h, -g_h, diag=diag_h)
                to_tr = Delta / norm(g_h)
                ag_value = minimize_quadratic_1d(a, b, 0, to_tr)[1]
                reg_term = -ag_value / Delta ** 2
            lsmr_op = regularized_lsq_operator(J_h, (diag_h + reg_term) ** 0.5)
            gn_h = lsmr(lsmr_op, f_augmented, **tr_options)[0]
            S = np.vstack((g_h, gn_h)).T
            S, _ = qr(S, mode='economic')
            JS = J_h.dot(S)
            B_S = np.dot(JS.T, JS) + np.dot(S.T * diag_h, S)
            g_S = S.T.dot(g_h)
        theta = max(0.995, 1 - g_norm)
        actual_reduction = -1
        while actual_reduction <= 0 and nfev < max_nfev:
            if tr_solver == 'exact':
                p_h, alpha, n_iter = solve_lsq_trust_region(n, m, uf, s, V, Delta, initial_alpha=alpha)
            elif tr_solver == 'lsmr':
                p_S, _ = solve_trust_region_2d(B_S, g_S, Delta)
                p_h = S.dot(p_S)
            p = d * p_h
            step, step_h, predicted_reduction = select_step(x, J_h, diag_h, g_h, p, p_h, d, Delta, lb, ub, theta)
            x_new = make_strictly_feasible(x + step, lb, ub, rstep=0)
            f_new = fun(x_new)
            nfev += 1
            step_h_norm = norm(step_h)
            if not np.all(np.isfinite(f_new)):
                Delta = 0.25 * step_h_norm
                continue
            if loss_function is not None:
                cost_new = loss_function(f_new, cost_only=True)
            else:
                cost_new = 0.5 * np.dot(f_new, f_new)
            actual_reduction = cost - cost_new
            Delta_new, ratio = update_tr_radius(Delta, actual_reduction, predicted_reduction, step_h_norm, step_h_norm > 0.95 * Delta)
            step_norm = norm(step)
            termination_status = check_termination(actual_reduction, cost, step_norm, norm(x), ratio, ftol, xtol)
            if termination_status is not None:
                break
            alpha *= Delta / Delta_new
            Delta = Delta_new
        if actual_reduction > 0:
            x = x_new
            f = f_new
            f_true = f.copy()
            cost = cost_new
            J = jac(x)
            njev += 1
            if loss_function is not None:
                rho = loss_function(f)
                J, f = scale_for_robust_loss_function(J, f, rho)
            g = compute_grad(J, f)
            if jac_scale:
                scale, scale_inv = compute_jac_scale(J, scale_inv)
        else:
            step_norm = 0
            actual_reduction = 0
        iteration += 1
        if callback is not None:
            intermediate_result = OptimizeResult(x=x, fun=f_true, nit=iteration, nfev=nfev)
            intermediate_result['cost'] = cost
            if _call_callback_maybe_halt(callback, intermediate_result):
                termination_status = -2
                break
    if termination_status is None:
        termination_status = 0
    active_mask = find_active_constraints(x, lb, ub, rtol=xtol)
    return OptimizeResult(x=x, cost=cost, fun=f_true, jac=J, grad=g, optimality=g_norm, active_mask=active_mask, nfev=nfev, njev=njev, status=termination_status)


def trf_no_bounds(fun, jac, x0, f0, J0, ftol, xtol, gtol, max_nfev, x_scale, loss_function, tr_solver, tr_options, verbose, callback=None):
    x = x0.copy()
    f = f0
    f_true = f.copy()
    nfev = 1
    J = J0
    njev = 1
    m, n = J.shape
    if loss_function is not None:
        rho = loss_function(f)
        cost = 0.5 * np.sum(rho[0])
        J, f = scale_for_robust_loss_function(J, f, rho)
    else:
        cost = 0.5 * np.dot(f, f)
    g = compute_grad(J, f)
    jac_scale = isinstance(x_scale, str) and x_scale == 'jac'
    if jac_scale:
        scale, scale_inv = compute_jac_scale(J)
    else:
        scale, scale_inv = (x_scale, 1 / x_scale)
    Delta = norm(x0 * scale_inv)
    if Delta == 0:
        Delta = 1.0
    if tr_solver == 'lsmr':
        reg_term = 0
        damp = tr_options.pop('damp', 0.0)
        regularize = tr_options.pop('regularize', True)
    if max_nfev is None:
        max_nfev = x0.size * 100
    alpha = 0.0
    termination_status = None
    iteration = 0
    step_norm = None
    actual_reduction = None
    if verbose == 2:
        print_header_nonlinear()
    while True:
        g_norm = norm(g, ord=np.inf)
        if g_norm < gtol:
            termination_status = 1
        if verbose == 2:
            print_iteration_nonlinear(iteration, nfev, cost, actual_reduction, step_norm, g_norm)
        if termination_status is not None or nfev == max_nfev:
            break
        d = scale
        g_h = d * g
        if tr_solver == 'exact':
            J_h = J * d
            U, s, V = svd(J_h, full_matrices=False)
            V = V.T
            uf = U.T.dot(f)
        elif tr_solver == 'lsmr':
            J_h = right_multiplied_operator(J, d)
            if regularize:
                a, b = build_quadratic_1d(J_h, g_h, -g_h)
                to_tr = Delta / norm(g_h)
                ag_value = minimize_quadratic_1d(a, b, 0, to_tr)[1]
                reg_term = -ag_value / Delta ** 2
            damp_full = (damp ** 2 + reg_term) ** 0.5
            gn_h = lsmr(J_h, f, damp=damp_full, **tr_options)[0]
            S = np.vstack((g_h, gn_h)).T
            S, _ = qr(S, mode='economic')
            JS = J_h.dot(S)
            B_S = np.dot(JS.T, JS)
            g_S = S.T.dot(g_h)
        actual_reduction = -1
        while actual_reduction <= 0 and nfev < max_nfev:
            if tr_solver == 'exact':
                step_h, alpha, n_iter = solve_lsq_trust_region(n, m, uf, s, V, Delta, initial_alpha=alpha)
            elif tr_solver == 'lsmr':
                p_S, _ = solve_trust_region_2d(B_S, g_S, Delta)
                step_h = S.dot(p_S)
            predicted_reduction = -evaluate_quadratic(J_h, g_h, step_h)
            step = d * step_h
            x_new = x + step
            f_new = fun(x_new)
            nfev += 1
            step_h_norm = norm(step_h)
            if not np.all(np.isfinite(f_new)):
                Delta = 0.25 * step_h_norm
                continue
            if loss_function is not None:
                cost_new = loss_function(f_new, cost_only=True)
            else:
                cost_new = 0.5 * np.dot(f_new, f_new)
            actual_reduction = cost - cost_new
            Delta_new, ratio = update_tr_radius(Delta, actual_reduction, predicted_reduction, step_h_norm, step_h_norm > 0.95 * Delta)
            step_norm = norm(step)
            termination_status = check_termination(actual_reduction, cost, step_norm, norm(x), ratio, ftol, xtol)
            if termination_status is not None:
                break
            alpha *= Delta / Delta_new
            Delta = Delta_new
        if actual_reduction > 0:
            x = x_new
            f = f_new
            f_true = f.copy()
            cost = cost_new
            J = jac(x)
            njev += 1
            if loss_function is not None:
                rho = loss_function(f)
                J, f = scale_for_robust_loss_function(J, f, rho)
            g = compute_grad(J, f)
            if jac_scale:
                scale, scale_inv = compute_jac_scale(J, scale_inv)
        else:
            step_norm = 0
            actual_reduction = 0
        iteration += 1
        if callback is not None:
            intermediate_result = OptimizeResult(x=x, fun=f_true, nit=iteration, nfev=nfev)
            intermediate_result['cost'] = cost
            if _call_callback_maybe_halt(callback, intermediate_result):
                termination_status = -2
                break
    if termination_status is None:
        termination_status = 0
    active_mask = np.zeros_like(x)
    return OptimizeResult(x=x, cost=cost, fun=f_true, jac=J, grad=g, optimality=g_norm, active_mask=active_mask, nfev=nfev, njev=njev, status=termination_status)


def lsmr_operator(Jop, d, active_set):
    m, n = Jop.shape

    def matvec(x):
        x_free = x.ravel().copy()
        x_free[active_set] = 0
        return Jop.matvec(x * d)

    def rmatvec(x):
        r = d * Jop.rmatvec(x)
        r[active_set] = 0
        return r
    return LinearOperator((m, n), matvec=matvec, rmatvec=rmatvec, dtype=float)


def find_intersection(x, tr_bounds, lb, ub):
    lb_centered = lb - x
    ub_centered = ub - x
    lb_total = np.maximum(lb_centered, -tr_bounds)
    ub_total = np.minimum(ub_centered, tr_bounds)
    orig_l = np.equal(lb_total, lb_centered)
    orig_u = np.equal(ub_total, ub_centered)
    tr_l = np.equal(lb_total, -tr_bounds)
    tr_u = np.equal(ub_total, tr_bounds)
    return (lb_total, ub_total, orig_l, orig_u, tr_l, tr_u)


def dogleg_step(x, newton_step, g, a, b, tr_bounds, lb, ub):
    lb_total, ub_total, orig_l, orig_u, tr_l, tr_u = find_intersection(x, tr_bounds, lb, ub)
    bound_hits = np.zeros_like(x, dtype=int)
    if in_bounds(newton_step, lb_total, ub_total):
        return (newton_step, bound_hits, False)
    to_bounds, _ = step_size_to_bound(np.zeros_like(x), -g, lb_total, ub_total)
    cauchy_step = -minimize_quadratic_1d(a, b, 0, to_bounds)[0] * g
    step_diff = newton_step - cauchy_step
    step_size, hits = step_size_to_bound(cauchy_step, step_diff, lb_total, ub_total)
    bound_hits[(hits < 0) & orig_l] = -1
    bound_hits[(hits > 0) & orig_u] = 1
    tr_hit = np.any((hits < 0) & tr_l | (hits > 0) & tr_u)
    return (cauchy_step + step_size * step_diff, bound_hits, tr_hit)


def dogbox(fun, jac, x0, f0, J0, lb, ub, ftol, xtol, gtol, max_nfev, x_scale, loss_function, tr_solver, tr_options, verbose, callback=None):
    f = f0
    f_true = f.copy()
    nfev = 1
    J = J0
    njev = 1
    if loss_function is not None:
        rho = loss_function(f)
        cost = 0.5 * np.sum(rho[0])
        J, f = scale_for_robust_loss_function(J, f, rho)
    else:
        cost = 0.5 * np.dot(f, f)
    g = compute_grad(J, f)
    jac_scale = isinstance(x_scale, str) and x_scale == 'jac'
    if jac_scale:
        scale, scale_inv = compute_jac_scale(J)
    else:
        scale, scale_inv = (x_scale, 1 / x_scale)
    Delta = norm(x0 * scale_inv, ord=np.inf)
    if Delta == 0:
        Delta = 1.0
    on_bound = np.zeros_like(x0, dtype=int)
    on_bound[np.equal(x0, lb)] = -1
    on_bound[np.equal(x0, ub)] = 1
    x = x0
    step = np.empty_like(x0)
    if max_nfev is None:
        max_nfev = x0.size * 100
    termination_status = None
    iteration = 0
    step_norm = None
    actual_reduction = None
    if verbose == 2:
        print_header_nonlinear()
    while True:
        active_set = on_bound * g < 0
        free_set = ~active_set
        g_free = g[free_set]
        g_full = g.copy()
        g[active_set] = 0
        g_norm = norm(g, ord=np.inf)
        if g_norm < gtol:
            termination_status = 1
        if verbose == 2:
            print_iteration_nonlinear(iteration, nfev, cost, actual_reduction, step_norm, g_norm)
        if termination_status is not None or nfev == max_nfev:
            break
        x_free = x[free_set]
        lb_free = lb[free_set]
        ub_free = ub[free_set]
        scale_free = scale[free_set]
        if tr_solver == 'exact':
            J_free = J[:, free_set]
            newton_step = lstsq(J_free, -f, rcond=-1)[0]
            a, b = build_quadratic_1d(J_free, g_free, -g_free)
        elif tr_solver == 'lsmr':
            Jop = aslinearoperator(J)
            lsmr_op = lsmr_operator(Jop, scale, active_set)
            newton_step = -lsmr(lsmr_op, f, **tr_options)[0][free_set]
            newton_step *= scale_free
            a, b = build_quadratic_1d(Jop, g, -g)
        actual_reduction = -1.0
        while actual_reduction <= 0 and nfev < max_nfev:
            tr_bounds = Delta * scale_free
            step_free, on_bound_free, tr_hit = dogleg_step(x_free, newton_step, g_free, a, b, tr_bounds, lb_free, ub_free)
            step.fill(0.0)
            step[free_set] = step_free
            if tr_solver == 'exact':
                predicted_reduction = -evaluate_quadratic(J_free, g_free, step_free)
            elif tr_solver == 'lsmr':
                predicted_reduction = -evaluate_quadratic(Jop, g, step)
            x_new = np.clip(x + step, lb, ub)
            f_new = fun(x_new)
            nfev += 1
            step_h_norm = norm(step * scale_inv, ord=np.inf)
            if not np.all(np.isfinite(f_new)):
                Delta = 0.25 * step_h_norm
                continue
            if loss_function is not None:
                cost_new = loss_function(f_new, cost_only=True)
            else:
                cost_new = 0.5 * np.dot(f_new, f_new)
            actual_reduction = cost - cost_new
            Delta, ratio = update_tr_radius(Delta, actual_reduction, predicted_reduction, step_h_norm, tr_hit)
            step_norm = norm(step)
            termination_status = check_termination(actual_reduction, cost, step_norm, norm(x), ratio, ftol, xtol)
            if termination_status is not None:
                break
        if actual_reduction > 0:
            on_bound[free_set] = on_bound_free
            x = x_new
            mask = on_bound == -1
            x[mask] = lb[mask]
            mask = on_bound == 1
            x[mask] = ub[mask]
            f = f_new
            f_true = f.copy()
            cost = cost_new
            J = jac(x)
            njev += 1
            if loss_function is not None:
                rho = loss_function(f)
                J, f = scale_for_robust_loss_function(J, f, rho)
            g = compute_grad(J, f)
            if jac_scale:
                scale, scale_inv = compute_jac_scale(J, scale_inv)
        else:
            step_norm = 0
            actual_reduction = 0
        iteration += 1
        if callback is not None:
            intermediate_result = OptimizeResult(x=x, fun=f, nit=iteration, nfev=nfev)
            intermediate_result['cost'] = cost_new
            if _call_callback_maybe_halt(callback, intermediate_result):
                termination_status = -2
                break
    if termination_status is None:
        termination_status = 0
    return OptimizeResult(x=x, cost=cost, fun=f_true, jac=J, grad=g_full, optimality=g_norm, active_mask=on_bound, nfev=nfev, njev=njev, status=termination_status)


TERMINATION_MESSAGES = {-2: 'Stopped because `callback` function raised `StopIteration` or returned `True`', -1: 'Improper input parameters status returned from `leastsq`', 0: 'The maximum number of function evaluations is exceeded.', 1: '`gtol` termination condition is satisfied.', 2: '`ftol` termination condition is satisfied.', 3: '`xtol` termination condition is satisfied.', 4: 'Both `ftol` and `xtol` termination conditions are satisfied.'}


FROM_MINPACK_TO_COMMON = {0: -1, 1: 2, 2: 3, 3: 4, 4: 1, 5: 0}


def call_minpack(fun, x0, jac, ftol, xtol, gtol, max_nfev, x_scale, jac_method=None):
    n = x0.size
    if x_scale is None or (isinstance(x_scale, str) and x_scale == 'jac'):
        diag = None
    else:
        diag = 1 / x_scale
    full_output = True
    col_deriv = False
    factor = 100.0
    if max_nfev is None:
        max_nfev = 100 * n
    xp = array_namespace(x0)
    x, info, status = _minpack._lmder(fun, jac, xp.astype(x0, x0.dtype), (), full_output, col_deriv, ftol, xtol, gtol, max_nfev, factor, diag)
    f = info['fvec']
    J = jac(x)
    cost = 0.5 * np.dot(f, f)
    g = J.T.dot(f)
    g_norm = norm(g, ord=np.inf)
    nfev = info['nfev']
    if callable(jac_method):
        njev = info.get('njev', None)
    else:
        njev = None
    status = FROM_MINPACK_TO_COMMON[status]
    active_mask = np.zeros_like(x0, dtype=int)
    return OptimizeResult(x=x, cost=cost, fun=f, jac=J, grad=g, optimality=g_norm, active_mask=active_mask, nfev=nfev, njev=njev, status=status)


def prepare_bounds(bounds, n):
    lb, ub = (np.asarray(b, dtype=float) for b in bounds)
    if lb.ndim == 0:
        lb = np.resize(lb, n)
    if ub.ndim == 0:
        ub = np.resize(ub, n)
    return (lb, ub)


def check_tolerance(ftol, xtol, gtol, method):

    def check(tol, name):
        if tol is None:
            tol = 0
        elif tol < EPS:
            warn(f'Setting `{name}` below the machine epsilon ({EPS:.2e}) effectively disables the corresponding termination condition.', stacklevel=3)
        return tol
    ftol = check(ftol, 'ftol')
    xtol = check(xtol, 'xtol')
    gtol = check(gtol, 'gtol')
    if method == 'lm' and (ftol < EPS or xtol < EPS or gtol < EPS):
        raise ValueError(f"All tolerances must be higher than machine epsilon ({EPS:.2e}) for method 'lm'.")
    elif ftol < EPS and xtol < EPS and (gtol < EPS):
        raise ValueError(f'At least one of the tolerances must be higher than machine epsilon ({EPS:.2e}).')
    return (ftol, xtol, gtol)


def check_x_scale(x_scale, x0, method):
    if x_scale is None:
        if method == 'lm':
            return 'jac'
        else:
            x_scale = 1.0
    if isinstance(x_scale, str) and x_scale == 'jac':
        return x_scale
    try:
        x_scale = np.asarray(x_scale, dtype=float)
        valid = np.all(np.isfinite(x_scale)) and np.all(x_scale > 0)
    except (ValueError, TypeError):
        valid = False
    if not valid:
        raise ValueError("`x_scale` must be 'jac' or array_like with positive numbers.")
    if x_scale.ndim == 0:
        x_scale = np.resize(x_scale, x0.shape)
    if x_scale.shape != x0.shape:
        raise ValueError('Inconsistent shapes between `x_scale` and `x0`.')
    return x_scale


def check_jac_sparsity(jac_sparsity, m, n):
    if jac_sparsity is None:
        return None
    if not issparse(jac_sparsity):
        jac_sparsity = np.atleast_2d(jac_sparsity)
    if jac_sparsity.shape != (m, n):
        raise ValueError('`jac_sparsity` has wrong shape.')
    return (jac_sparsity, group_columns(jac_sparsity))


def huber(z, rho, cost_only):
    mask = z <= 1
    rho[0, mask] = z[mask]
    rho[0, ~mask] = 2 * z[~mask] ** 0.5 - 1
    if cost_only:
        return
    rho[1, mask] = 1
    rho[1, ~mask] = z[~mask] ** (-0.5)
    rho[2, mask] = 0
    rho[2, ~mask] = -0.5 * z[~mask] ** (-1.5)


def soft_l1(z, rho, cost_only):
    t = 1 + z
    rho[0] = 2 * (t ** 0.5 - 1)
    if cost_only:
        return
    rho[1] = t ** (-0.5)
    rho[2] = -0.5 * t ** (-1.5)


def cauchy(z, rho, cost_only):
    rho[0] = np.log1p(z)
    if cost_only:
        return
    t = 1 + z
    rho[1] = 1 / t
    rho[2] = -1 / t ** 2


def arctan(z, rho, cost_only):
    rho[0] = np.arctan(z)
    if cost_only:
        return
    t = 1 + z ** 2
    rho[1] = 1 / t
    rho[2] = -2 * z / t ** 2


IMPLEMENTED_LOSSES = dict(linear=None, huber=huber, soft_l1=soft_l1, cauchy=cauchy, arctan=arctan)


def construct_loss_function(m, loss, f_scale):
    if loss == 'linear':
        return None
    if not callable(loss):
        loss = IMPLEMENTED_LOSSES[loss]
        rho = np.empty((3, m))

        def loss_function(f, cost_only=False):
            z = (f / f_scale) ** 2
            loss(z, rho, cost_only=cost_only)
            if cost_only:
                return 0.5 * f_scale ** 2 * np.sum(rho[0])
            rho[0] *= f_scale ** 2
            rho[2] /= f_scale ** 2
            return rho
    else:

        def loss_function(f, cost_only=False):
            z = (f / f_scale) ** 2
            rho = loss(z)
            if cost_only:
                return 0.5 * f_scale ** 2 * np.sum(rho[0])
            rho[0] *= f_scale ** 2
            rho[2] /= f_scale ** 2
            return rho
    return loss_function


class _WrapArgsKwargs:

    def __init__(self, f, args=(), kwargs=None):
        self.f = f
        self.args = args
        self.kwargs = kwargs or {}

    def __call__(self, x):
        return self.f(x, *self.args, **self.kwargs)


@_workers_wrapper
def least_squares(fun, x0, jac='2-point', bounds=(-np.inf, np.inf), method='trf', ftol=1e-08, xtol=1e-08, gtol=1e-08, x_scale=None, loss='linear', f_scale=1.0, diff_step=None, tr_solver=None, tr_options=None, jac_sparsity=None, max_nfev=None, verbose=0, args=(), kwargs=None, callback=None, workers=None):
    if method not in ['trf', 'dogbox', 'lm']:
        raise ValueError("`method` must be 'trf', 'dogbox' or 'lm'.")
    if jac not in ['2-point', '3-point', 'cs'] and (not callable(jac)):
        raise ValueError("`jac` must be '2-point', '3-point', 'cs' or callable.")
    if tr_solver not in [None, 'exact', 'lsmr']:
        raise ValueError("`tr_solver` must be None, 'exact' or 'lsmr'.")
    if loss not in IMPLEMENTED_LOSSES and (not callable(loss)):
        raise ValueError(f'`loss` must be one of {IMPLEMENTED_LOSSES.keys()} or a callable.')
    if method == 'lm' and loss != 'linear':
        raise ValueError("method='lm' supports only 'linear' loss function.")
    if verbose not in [0, 1, 2]:
        raise ValueError('`verbose` must be in [0, 1, 2].')
    if max_nfev is not None and max_nfev <= 0:
        raise ValueError('`max_nfev` must be None or positive integer.')
    if np.iscomplexobj(x0):
        raise ValueError('`x0` must be real.')
    x0 = np.atleast_1d(x0).astype(float)
    if x0.ndim > 1:
        raise ValueError('`x0` must have at most 1 dimension.')
    if isinstance(bounds, Bounds):
        lb, ub = (bounds.lb, bounds.ub)
        bounds = (lb, ub)
    elif len(bounds) == 2:
        lb, ub = prepare_bounds(bounds, x0.shape[0])
    else:
        raise ValueError('`bounds` must contain 2 elements.')
    if method == 'lm' and (not np.all((lb == -np.inf) & (ub == np.inf))):
        raise ValueError("Method 'lm' doesn't support bounds.")
    if lb.shape != x0.shape or ub.shape != x0.shape:
        raise ValueError('Inconsistent shapes between bounds and `x0`.')
    if np.any(lb >= ub):
        raise ValueError('Each lower bound must be strictly less than each upper bound.')
    if not in_bounds(x0, lb, ub):
        raise ValueError('Initial guess is outside of provided bounds')
    x_scale = check_x_scale(x_scale, x0, method)
    ftol, xtol, gtol = check_tolerance(ftol, xtol, gtol, method)
    if method == 'trf':
        x0 = make_strictly_feasible(x0, lb, ub)
    if tr_options is None:
        tr_options = {}
    fun_wrapped = _WrapArgsKwargs(fun, args=args, kwargs=kwargs)
    jac_wrapped = jac
    if callable(jac):
        jac_wrapped = _WrapArgsKwargs(jac, args=args, kwargs=kwargs)

    def _dummy_hess(x, *args):
        return x
    vector_fun = VectorFunction(fun_wrapped, x0, jac_wrapped, _dummy_hess, finite_diff_rel_step=diff_step, finite_diff_jac_sparsity=jac_sparsity, finite_diff_bounds=bounds, workers=workers)
    f0 = vector_fun.fun(x0)
    J0 = vector_fun.jac(x0)
    if f0.ndim != 1:
        raise ValueError(f'`fun` must return at most 1-d array_like. f0.shape: {f0.shape}')
    if not np.all(np.isfinite(f0)):
        raise ValueError('Residuals are not finite in the initial point.')
    n = x0.size
    m = f0.size
    if method == 'lm' and m < n:
        raise ValueError("Method 'lm' doesn't work when the number of residuals is less than the number of variables.")
    loss_function = construct_loss_function(m, loss, f_scale)
    if callable(loss):
        rho = loss_function(f0)
        if rho.shape != (3, m):
            raise ValueError('The return value of `loss` callable has wrong shape.')
        initial_cost = 0.5 * np.sum(rho[0])
    elif loss_function is not None:
        initial_cost = loss_function(f0, cost_only=True)
    else:
        initial_cost = 0.5 * np.dot(f0, f0)
    if not callable(jac):
        if method == 'lm':
            if jac_sparsity is not None:
                raise ValueError("method='lm' does not support `jac_sparsity`.")
        else:
            _ = check_jac_sparsity(jac_sparsity, m, n)
            if jac_sparsity is not None and tr_solver == 'exact':
                raise ValueError("tr_solver='exact' is incompatible with `jac_sparsity`.")
    if J0.shape != (m, n):
        raise ValueError(f'The return value of `jac` has wrong shape: expected {(m, n)}, actual {J0.shape}.')
    if not isinstance(J0, np.ndarray):
        if method == 'lm':
            raise ValueError("method='lm' works only with dense Jacobian matrices.")
        if tr_solver == 'exact':
            raise ValueError("tr_solver='exact' works only with dense Jacobian matrices.")
    jac_scale = isinstance(x_scale, str) and x_scale == 'jac'
    if isinstance(J0, LinearOperator) and jac_scale:
        raise ValueError("x_scale='jac' can't be used when `jac` returns LinearOperator.")
    if tr_solver is None:
        if isinstance(J0, np.ndarray):
            tr_solver = 'exact'
        else:
            tr_solver = 'lsmr'
    callback_wrapped = _wrap_callback(callback)
    if method == 'lm':
        if callback is not None:
            warn('Callback function specified, but not supported with `lm` method.', stacklevel=2)
        result = call_minpack(vector_fun.fun, x0, vector_fun.jac, ftol, xtol, gtol, max_nfev, x_scale, jac_method=jac)
    elif method == 'trf':
        result = trf(vector_fun.fun, vector_fun.jac, x0, f0, J0, lb, ub, ftol, xtol, gtol, max_nfev, x_scale, loss_function, tr_solver, tr_options.copy(), verbose, callback=callback_wrapped)
    elif method == 'dogbox':
        if tr_solver == 'lsmr' and 'regularize' in tr_options:
            warn("The keyword 'regularize' in `tr_options` is not relevant for 'dogbox' method.", stacklevel=2)
            tr_options = tr_options.copy()
            del tr_options['regularize']
        result = dogbox(vector_fun.fun, vector_fun.jac, x0, f0, J0, lb, ub, ftol, xtol, gtol, max_nfev, x_scale, loss_function, tr_solver, tr_options, verbose, callback=callback_wrapped)
    result.message = TERMINATION_MESSAGES[result.status]
    result.success = result.status > 0
    if verbose >= 1:
        print(result.message)
        print(f'Function evaluations {result.nfev}, initial cost {initial_cost:.4e}, final cost {result.cost:.4e}, first-order optimality {result.optimality:.2e}.')
    return result
