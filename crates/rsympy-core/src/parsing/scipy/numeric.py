# `scipy.integrate.quad` (_quadpack_py.py) without its special cases.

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
