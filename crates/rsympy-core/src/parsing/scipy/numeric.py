# `scipy.integrate` and `scipy.optimize` (_quadpack_py.py, _zeros_py.py) as
# far as SymPy's printers and functions use them.

class IntegrationWarning(UserWarning):
    pass

def quad(func, a, b, args=(), full_output=0, epsabs=1.49e-08, epsrel=1.49e-08, limit=50, points=None, weight=None, wvar=None, wopts=None, maxp1=50, limlst=50, complex_func=False):
    import warnings
    from scipy.integrate import _quad, _not_ported
    if points is not None or weight is not None or complex_func:
        _not_ported('quad with points, a weight or a complex function')
    if not isinstance(args, tuple):
        args = (args,)
    a, b = float(a), float(b)
    if a == b:
        if full_output:
            _not_ported('quad with full_output')
        return (0., 0.)
    flip, a, b = b < a, min(a, b), max(a, b)
    value, error, neval, ier = _quad(func, a, b, args, float(epsabs), float(epsrel), limit)
    if flip:
        value = -value
    if full_output:
        return (value, error, {'neval': neval})
    if ier == 0:
        return (value, error)
    if ier == 6:
        if epsabs <= 0:
            raise ValueError("If 'epsabs'<=0, 'epsrel' must be greater than both"
                             " 5e-29 and 50*(machine epsilon).")
        raise ValueError("Invalid 'limit' argument. There must be at least one subinterval")
    msgs = {1: f"The maximum number of subdivisions ({limit}) has been achieved.\n  "
               f"If increasing the limit yields no improvement it is advised to "
               f"analyze \n  the integrand in order to determine the difficulties.  "
               f"If the position of a \n  local difficulty can be determined "
               f"(singularity, discontinuity) one will \n  probably gain from "
               f"splitting up the interval and calling the integrator \n  on the "
               f"subranges.  Perhaps a special-purpose integrator should be used.",
            2: "The occurrence of roundoff error is detected, which prevents \n  "
               "the requested tolerance from being achieved.  "
               "The error may be \n  underestimated.",
            3: "Extremely bad integrand behavior occurs at some points of the\n  "
               "integration interval.",
            4: "The algorithm does not converge.  Roundoff error is detected\n  "
               "in the extrapolation table.  It is assumed that the requested "
               "tolerance\n  cannot be achieved, and that the returned result "
               "(if full_output = 1) is \n  the best which can be obtained.",
            5: "The integral is probably divergent, or slowly convergent."}
    warnings.warn(msgs[ier], IntegrationWarning, stacklevel=2)
    return (value, error)

def nquad(func, ranges, args=None, opts=None, full_output=False):
    from scipy.integrate import _not_ported
    if opts is not None or full_output:
        _not_ported('nquad with options')
    depth = len(ranges)
    errors = []

    def integrate(level, args):
        # (the last range is the outermost)
        limits = ranges[-(level + 1)]
        low, high = limits(*args) if callable(limits) else limits
        if level + 1 == depth:
            f = func
        else:
            f = lambda *more: integrate(level + 1, more)
        value, error = quad(f, low, high, args=args)
        errors.append(error)
        return value

    value = integrate(0, tuple(args) if args is not None else ())
    return value, max(errors)

def brentq(f, a, b, args=(), xtol=2e-12, rtol=8.881784197001252e-16, maxiter=100, full_output=False, disp=True):
    from scipy.optimize import _brentq, _not_ported
    if full_output or not disp:
        _not_ported('brentq with full_output')
    if not isinstance(args, tuple):
        args = (args,)
    if xtol <= 0:
        raise ValueError(f"xtol too small ({xtol:g} <= 0)")
    if rtol < 8.881784197001252e-16:
        raise ValueError(f"rtol too small ({rtol:g} < {8.881784197001252e-16:g})")
    return _brentq(f, float(a), float(b), args, float(xtol), float(rtol), maxiter)

def newton(func, x0, fprime=None, args=(), tol=1.48e-08, maxiter=50, fprime2=None, x1=None, rtol=0.0, full_output=False, disp=True):
    import numpy as np
    from scipy.optimize import _not_ported
    if tol <= 0:
        raise ValueError(f"tol too small ({tol:g} <= 0)")
    if maxiter < 1:
        raise ValueError("maxiter must be greater than 0")
    if np.size(x0) > 1 or full_output or not disp:
        _not_ported('newton for arrays or with full_output')
    # Convert to float (don't use float(x0); this works also for complex x0)
    p0 = np.asarray(x0)[()] * 1.0
    if fprime is not None:
        for itr in range(maxiter):
            # first evaluate fval
            fval = func(p0, *args)
            # If fval is 0, a root has been found, then terminate
            if fval == 0:
                return p0
            fder = fprime(p0, *args)
            if fder == 0:
                raise RuntimeError(f"Derivative was zero. Failed to converge after {itr + 1} iterations,"
                                   f" value is {p0}.")
            newton_step = fval / fder
            if fprime2:
                fder2 = fprime2(p0, *args)
                # Halley's method
                adj = newton_step * fder2 / fder / 2
                if np.abs(adj) < 1:
                    newton_step /= 1.0 - adj
            p = p0 - newton_step
            if np.isclose(p, p0, rtol=rtol, atol=tol):
                return p
            p0 = p
    else:
        # Secant method
        if x1 is not None:
            if x1 == x0:
                raise ValueError("x1 and x0 must be different")
            p1 = x1
        else:
            eps = 1e-4
            p1 = p0 * (1 + eps)
            p1 += (eps if p1 >= 0 else -eps)
        q0 = func(p0, *args)
        q1 = func(p1, *args)
        if abs(q1) < abs(q0):
            p0, p1, q0, q1 = p1, p0, q1, q0
        for itr in range(maxiter):
            if q1 == q0:
                if p1 != p0:
                    raise RuntimeError(f"Tolerance of {p1 - p0} reached. Failed to converge after"
                                       f" {itr + 1} iterations, value is {p1}.")
                return (p1 + p0) / 2.0
            else:
                if abs(q1) > abs(q0):
                    p = (-q0 / q1 * p1 + p0) / (1 - q0 / q1)
                else:
                    p = (-q1 / q0 * p0 + p1) / (1 - q1 / q0)
            if np.isclose(p, p1, rtol=rtol, atol=tol):
                return p
            p0, q0 = p1, q1
            p1 = p
            q1 = func(p1, *args)
    raise RuntimeError(f"Failed to converge after {itr + 1} iterations, value is {p}.")
