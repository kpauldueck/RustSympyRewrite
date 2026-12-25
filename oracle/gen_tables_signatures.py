"""What the calls of SymPy's functions and methods may look like.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_tables_signatures.py

Writes crates/rsympy-core/src/parsing/generated_signatures.rs: the parameters
of each function, of each method and of the `__new__` or `__init__` of each
class of the modules of SymPy, for the `TypeError`s of calls that do not fit.
Private functions are left out, and a function if every call fits, or if a call with too many or
without any arguments does not raise the error that its parameters say
(some decorators take the call first).
"""

import inspect
import io
import pathlib
import types
import warnings
from contextlib import redirect_stderr, redirect_stdout

from gen_tables_members import classes, modules, path

OUT = (pathlib.Path(__file__).parent.parent
       / "crates/rsympy-core/src/parsing/generated_signatures.rs")

SKIPPED = ("sympy.conftest", "sympy.testing.", "sympy.interactive.", "sympy.parsing.latex._antlr",
           "sympy.parsing.autolev._antlr", "sympy.this")


def listed(names):
    names = [repr(n) for n in names]
    if len(names) < 3:
        return " and ".join(names)
    return ", ".join(names[:-1]) + ", and " + names[-1]


def too_many(f, given):
    """The error of a call with `given` arguments by position."""
    most = f.__code__.co_argcount
    least = most - len(f.__defaults__ or ())
    takes = f"from {least} to {most}" if least < most else str(most)
    s = "" if takes == "1" else "s"
    were = "was" if given == 1 else "were"
    return (f"{f.__qualname__}() takes {takes} positional argument{s}"
            f" but {given} {were} given")


def missing(f):
    """The error of a call without arguments."""
    code = f.__code__
    names = code.co_varnames[:code.co_argcount - len(f.__defaults__ or ())]
    kind = "positional"
    if not names:
        names = code.co_varnames[code.co_argcount:][:code.co_kwonlyargcount]
        names = [n for n in names if n not in (f.__kwdefaults__ or {})]
        kind = "keyword-only"
    if not names:
        return None
    s = "" if len(names) == 1 else "s"
    return (f"{f.__qualname__}() missing {len(names)} required {kind}"
            f" argument{s}: {listed(names)}")


def raises(f, args, text):
    """Whether the call raises the `TypeError` with this text."""
    try:
        with warnings.catch_warnings(), redirect_stdout(io.StringIO()), \
                redirect_stderr(io.StringIO()):
            warnings.simplefilter("ignore")
            f(*args)
    except TypeError as e:
        return str(e) == text
    except (Exception, SystemExit):
        pass
    return False


def signature(f, call):
    """The parameters of the function of Python code that `f` is or wraps,
    `None` if `call`, which gets the arguments, is not checked by them."""
    while f is not None:
        if isinstance(f, types.FunctionType):
            code = f.__code__
            varargs = bool(code.co_flags & inspect.CO_VARARGS)
            checks = []
            if not varargs:
                given = code.co_argcount + 2
                checks.append((given, too_many(f, given)))
            if missing(f):
                checks.append((0, missing(f)))
            if checks and all(raises(call, [object()]*n, text) for n, text in checks):
                return write(f)
        f = getattr(f, "__wrapped__", None)
    return None


def write(f):
    code = f.__code__
    names = list(code.co_varnames)
    n, m = code.co_argcount, code.co_kwonlyargcount
    least = n - len(f.__defaults__ or ())
    out = [a + "=" * (i >= least) for i, a in enumerate(names[:n])]
    if code.co_posonlyargcount:
        out.insert(code.co_posonlyargcount, "/")
    varargs = bool(code.co_flags & inspect.CO_VARARGS)
    if varargs or m:
        out.append("*")
    out += [a + "=" * (a in (f.__kwdefaults__ or {})) for a in names[n:n + m]]
    if code.co_flags & inspect.CO_VARKEYWORDS:
        out.append("**")
    # `*` alone is followed by names that only keywords give; `*args` is `*,`
    if varargs:
        out[out.index("*")] = "*,"
    return f.__qualname__, " ".join(out)


def functions():
    for m in modules():
        if m.__name__.startswith(SKIPPED):
            continue
        for name in sorted(vars(m)):
            f = vars(m)[name]
            if isinstance(f, types.FunctionType) or hasattr(f, "__wrapped__"):
                if (getattr(f, "__module__", None) == m.__name__ and not name.startswith("_")
                        and not inspect.isclass(f)):
                    yield f"{m.__name__}.{f.__qualname__}", f, f, ""
    for p, c in classes().items():
        if not p.startswith("sympy.") or p.startswith(SKIPPED):
            continue
        for name, v in sorted(vars(c).items()):
            if name.startswith("_") and name not in ("__new__", "__init__", "__call__"):
                continue
            kind, f = "", v
            if isinstance(v, staticmethod):
                kind, f = "static" if name != "__new__" else "", v.__func__
            elif isinstance(v, classmethod):
                kind, f = "class", v.__func__
            if isinstance(f, types.FunctionType) or hasattr(f, "__wrapped__"):
                yield f"{p}.{name}", f, f, kind


def main():
    rows = {}
    for key, f, call, kind in functions():
        found = signature(f, call)
        if found is None or "<locals>" in key + found[0]:
            continue
        name, text = found
        # the name that the error says, if it is not the end of the path
        if not key.endswith("." + name):
            text = f"{name}: {text}"
        if kind:
            text = f"@{kind} {text}"
        rows[key] = text
    body = "\n".join(f'    ("{k}", "{v}"),' for k, v in sorted(rows.items()))
    OUT.write_text(
        "// Generated by oracle/gen_tables_signatures.py from live SymPy. Do not edit.\n\n"
        "/// Sorted by path: a function and its parameters. `@static` and `@class`\n"
        "/// mark the methods that get no object or the class; a name before `:` is\n"
        "/// what errors call the function if that is not the end of the path; `=`\n"
        "/// follows a parameter with a default, `/` those that are given by place\n"
        "/// only, `*` comes before those that are given by name only, `*,` takes\n"
        "/// the other places and `**` the other names.\n"
        "#[rustfmt::skip]\n"
        "pub(crate) static SIGNATURES: &[(&str, &str)] = &[\n"
        + body + "\n];\n")


if __name__ == "__main__":
    main()
