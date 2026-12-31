"""How the recorder writes down numerical values: numpy's arrays and numbers,
and the functions that go with them. Only for the files `codec.for_file`
names, so the other recordings stay as they are.

    New_(7, 'numpy.ndarray', ('float64', (2, 3, ), '0.0 0.5 ...', ), {})
        an array: its dtype, its shape and every number in C order, as
        Python's `repr` gives it, which reads back to the same bits (a nan's
        sign is not kept). A complex number is two of them, its real and its
        imaginary part. A number of its own for each array, because arrays
        are changed in place.
    numpy.float64(float('0.5'))
        a number of one of numpy's types
    numpy.rad2deg
        a function of numpy's namespace
    Lambdified_((x, ), cos(x), None, False)
        what `lambdify(args, expr, modules, dummify=...)` returned in
        `sympy.plotting.series`. The call determines the function.

Anything else stays `Unencodable`.
"""

import functools
import sys
import types

import codec

try:
    import numpy as np
except ImportError:
    np = None

DTYPES = ("float64", "complex128", "int64", "bool")
SCALARS = () if np is None else (np.float64, np.complex128, np.int64, np.bool_)


def is_value(v):
    return isinstance(v, (np.ndarray, np.generic))


def text(v, printer):
    """The text of one of the values above; None for any other value."""
    t = type(v)
    if t in SCALARS:
        return f"numpy.{t.__name__}({printer._print(v.item())})"
    if t is np.ndarray:
        if printer.codec is None or v.dtype.name not in DTYPES:
            raise codec.Unencodable("a numpy.ndarray")
        shape, data = printer._print(v.shape), numbers(v)
        if printer.blank:
            return f"numpy.ndarray('{v.dtype.name}', {shape}, '{data}')"
        n, old = printer._number(v)
        if old:
            return f"Ref_({n})"
        return f"New_({n}, 'numpy.ndarray', ('{v.dtype.name}', {shape}, '{data}', ), {{}})"
    if t is np.ufunc and getattr(np, v.__name__, None) is v:
        return f"numpy.{v.__name__}"
    if t is types.FunctionType and codec.global_name(v) is None:
        made = getattr(v, "__lambdified__", None)
        if made is not None:
            return f"Lambdified_({', '.join(map(printer._print, made))})"
    return None


def encode(v):
    """The JSON form of a value of one of these types by itself."""
    t = type(v)
    if t is np.ufunc and getattr(np, v.__name__, None) is v:
        return {"global": f"numpy.{v.__name__}"}
    if t is types.FunctionType:
        s = text(v, codec._Text(codec.Codec()))
        return s and {"obj": ["builtins.function", s]}
    return None


def numbers(a):
    if a.dtype == np.complex128:
        a = np.ascontiguousarray(a).reshape(-1).view(np.float64)
    return " ".join(map(repr, a.reshape(-1).tolist()))


def array(dtype, shape, data):
    items = data.split()
    if dtype == "bool":
        flat = np.array([x == "True" for x in items], dtype=bool)
    elif dtype == "int64":
        flat = np.array([int(x) for x in items], dtype=np.int64)
    else:
        flat = np.array([float(x) for x in items], dtype=np.float64)
        if dtype == "complex128":
            flat = flat.view(np.complex128)
    return flat.reshape(shape)


# ---------------------------------------------------------------------------
# functions


def watch_lambdify():
    """Has `sympy.plotting.series` note what it gave `lambdify`."""
    import sympy.plotting.series as series
    lambdify = series.lambdify
    if hasattr(lambdify, "__watched__"):
        return

    @functools.wraps(lambdify)
    def noted(args, expr, modules=None, *more, dummify=False, **kwargs):
        f = lambdify(args, expr, modules, *more, dummify=dummify, **kwargs)
        if not more and not kwargs:
            f.__lambdified__ = (tuple(args), expr, modules, dummify)
        return f

    noted.__watched__ = True
    series.lambdify = noted


def make_lambdified(args, expr, modules, dummify):
    series = sys.modules["sympy.plotting.series"]
    return series.lambdify(list(args), expr, modules=modules, dummify=dummify)
