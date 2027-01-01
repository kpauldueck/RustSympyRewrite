# Copied from SciPy 1.18.1 by oracle/gen_tables_scipy_sources.py. Do not edit.
# Copyright (c) 2001-2002 Enthought, Inc. 2003, SciPy Developers; the licence
# is in crates/rsympy-scipy/LICENSE-SCIPY.
# From: integrate/_odepack_py
import numpy as np
from copy import copy
import warnings
from scipy._copied.shared import _odepack


class ODEintWarning(Warning):
    pass


_msgs = {2: 'Integration successful.', 1: 'Nothing was done; the integration time was 0.', -1: 'Excess work done on this call (perhaps wrong Dfun type).', -2: 'Excess accuracy requested (tolerances too small).', -3: 'Illegal input detected (internal error).', -4: 'Repeated error test failures (internal error).', -5: 'Repeated convergence failures (perhaps bad Jacobian or tolerances).', -6: 'Error weight became zero during problem.', -7: 'Internal workspace insufficient to finish (internal error).', -8: 'Run terminated (internal error).'}


def odeint(func, y0, t, args=(), Dfun=None, col_deriv=0, full_output=0, ml=None, mu=None, rtol=None, atol=None, tcrit=None, h0=0.0, hmax=0.0, hmin=0.0, ixpr=0, mxstep=0, mxhnil=0, mxordn=12, mxords=5, printmessg=0, tfirst=False):
    if ml is None:
        ml = -1
    if mu is None:
        mu = -1
    dt = np.diff(t)
    if not ((dt >= 0).all() or (dt <= 0).all()):
        raise ValueError('The values in t must be monotonically increasing or monotonically decreasing; repeated values are allowed.')
    t = copy(t)
    y0 = copy(y0)
    output = _odepack.odeint(func, y0, t, args, Dfun, col_deriv, ml, mu, full_output, rtol, atol, tcrit, h0, hmax, hmin, ixpr, mxstep, mxhnil, mxordn, mxords, int(bool(tfirst)))
    if output[-1] < 0:
        warning_msg = f'{_msgs[output[-1]]} Run with full_output = 1 to get quantitative information.'
        warnings.warn(warning_msg, ODEintWarning, stacklevel=2)
    elif printmessg:
        warning_msg = _msgs[output[-1]]
        warnings.warn(warning_msg, ODEintWarning, stacklevel=2)
    if full_output:
        output[1]['message'] = _msgs[output[-1]]
    output = output[:-1]
    if len(output) == 1:
        return output[0]
    else:
        return output
