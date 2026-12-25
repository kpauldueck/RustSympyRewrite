"""Generate rsympy-core's parser tables from the pinned SymPy and Python.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python .venv/bin/python oracle/gen_tables_parser.py

Writes crates/rsympy-core/src/parsing/generated_namespace.rs. Everything in
it is read off live objects, so the Rust side never retypes them:

- the default `global_dict` of `parse_expr` (`from sympy import *`, the
  builtin functions, `max`/`min`) and the `builtins` module: for each name,
  what `auto_symbol` and `_token_callable` ask about its object (is it a
  Basic instance, an `AssumptionKeys`, a class, callable, a Symbol, true),
  and which object it is (`module.qualname`, or the expression encoding
  of a Basic instance rsympy models);
- `keyword.kwlist`;
- the names `unicodedata.lookup('GREEK SMALL LETTER ' + name)` accepts
  (`_token_splittable`);
- the characters `str.isspace`, `str.isdigit` and `str.isprintable` accept
  (`str.strip`, `split_symbols`, `repr(str)`);
- the modelled SymPy classes whose instances are callable.

CI regenerates the file and fails if it differs from what is committed.
"""

import builtins
import keyword
import pathlib
import subprocess
import sys
import types
import unicodedata
import warnings

import sympy as sp
from sympy.assumptions.ask import AssumptionKeys
from sympy import preorder_traversal
from sympy.core.basic import Basic
from sympy.external.gmpy import GROUND_TYPES
from sympy.functions.elementary.miscellaneous import Max, Min

import gen_core_tables
from exprenc import enc

assert sp.__version__ == "1.14.0", sp.__version__
assert GROUND_TYPES == "python", "set SYMPY_GROUND_TYPES=python"
assert sys.version_info[:2] == (3, 13), sys.version

OUT = (pathlib.Path(__file__).parent.parent / "crates" / "rsympy-core" / "src" / "parsing"
       / "generated_namespace.rs")

MODELLED = {cls for _, cls in gen_core_tables.CLASSES}


def default_global_dict():
    """`parse_expr`'s default `global_dict`, built the way it builds it."""
    global_dict = {}
    exec("from sympy import *", global_dict)
    for name, obj in vars(builtins).items():
        if isinstance(obj, types.BuiltinFunctionType):
            global_dict[name] = obj
    global_dict["max"] = Max
    global_dict["min"] = Min
    return global_dict


def target(obj):
    """Which object this is, as the Rust evaluator identifies it."""
    if isinstance(obj, Basic) and not isinstance(obj, type):
        if all(type(a) in MODELLED for a in preorder_traversal(obj)):
            return "basic:" + enc(obj)
        return "unmodelled:" + type(obj).__name__
    if isinstance(obj, (type, types.FunctionType, types.BuiltinFunctionType)):
        return f"{obj.__module__}.{obj.__qualname__}"
    if type(obj).__name__ in ("_PrintFunction", "_lru_cache_wrapper"):  # around a function
        return target(obj.__wrapped__)
    return "object:" + type(obj).__name__


def truthy(obj):
    try:
        with warnings.catch_warnings():
            # bool(NotImplemented) warns
            warnings.simplefilter("ignore", DeprecationWarning)
            return bool(obj)
    except Exception:  # noqa: BLE001: e.g. Relational.__bool__ raises
        return None


def kind(obj):
    if isinstance(obj, Basic) and not isinstance(obj, type):
        return "Basic"
    if isinstance(obj, AssumptionKeys):
        return "AssumptionKeys"
    if isinstance(obj, type):
        return "Type"
    if callable(obj):
        return "Callable"
    return "Other"


def entry(name, obj):
    defined = isinstance(obj, (AssumptionKeys, Basic, type)) or callable(obj)
    t = truthy(obj)
    t = "N" if t is None else "T" if t else "F"
    flags = "".join(f for f, on in (("d", defined), ("c", callable(obj)),
                                     ("s", isinstance(obj, sp.Symbol))) if on)
    return (f"    e({rust_str(name)}, {kind(obj)}, {rust_str(flags)}, {t}, "
            f"{rust_str(target(obj))}),")


def rust_str(s):
    out = []
    for c in s:
        if c in '"\\':
            out.append("\\" + c)
        elif 32 <= ord(c) < 127:
            out.append(c)
        else:
            out.append(f"\\u{{{ord(c):x}}}")
    return '"' + "".join(out) + '"'


def ranges(pred):
    """Maximal [lo, hi] code point ranges where pred(chr(c)) holds."""
    out = []
    lo = None
    for c in range(0x110000):
        ok = pred(chr(c))
        if ok and lo is None:
            lo = c
        elif not ok and lo is not None:
            out.append((lo, c - 1))
            lo = None
    if lo is not None:
        out.append((lo, 0x10FFFF))
    return out


def greek_suffixes():
    """Every `name` with `unicodedata.lookup('GREEK SMALL LETTER ' + name)`
    defined, upper-cased (lookup compares ASCII-case-insensitively): the
    character names, plus any alias a single name word reaches."""
    prefix = "GREEK SMALL LETTER "
    found = set()
    words = set()
    for c in range(0x110000):
        name = unicodedata.name(chr(c), "")
        if name:
            words.update(name.split())
            if name.startswith(prefix):
                found.add(name[len(prefix):])
    for w in words:
        try:
            unicodedata.lookup(prefix + w)
        except KeyError:
            continue
        found.add(w)
    for s in found:
        assert unicodedata.lookup(prefix + s.lower())
    return sorted(found)


def nfc_maybe():
    """Code points that may compose with the character before them (a
    superset of NFC_Quick_Check=Maybe): the second character of every
    two-character canonical decomposition, and the Hangul V and T jamo."""
    out = set(range(0x1161, 0x1176)) | set(range(0x11A8, 0x11C3))
    for c in range(0x110000):
        d = unicodedata.decomposition(chr(c))
        if d and not d.startswith("<"):
            parts = d.split()
            if len(parts) == 2:
                out.add(int(parts[1], 16))
    return out


def callable_classes():
    out = []
    for name, cls in gen_core_tables.CLASSES:
        if any("__call__" in vars(k) for k in cls.__mro__ if k is not type):
            out.append(cls.__name__)
    return out


def lines():
    out = ["// @generated by oracle/gen_tables_parser.py from SymPy 1.14.0 and Python 3.13.",
           "// Do not edit.", ""]
    out.append("use super::namespace::NsEntry;")
    out.append("use super::namespace::NsKind::{self, *};")
    out.append("use super::namespace::Truth::{self, *};")
    out.append("")
    out.append("/// An entry: name, kind, flags (`d`efined for `auto_symbol`, `c`allable,")
    out.append("/// `s`ymbol instance), `bool(obj)` (`N`: raises) and the object's identity.")
    out.append("const fn e(name: &'static str, kind: NsKind, flags: &'static str, truthy: Truth,")
    out.append("           target: &'static str) -> NsEntry {")
    out.append("    NsEntry::new(name, kind, flags, truthy, target)")
    out.append("}")
    out.append("")
    g = default_global_dict()
    out.append("/// `parse_expr`'s default `global_dict`, sorted by name.")
    out.append("pub(crate) static DEFAULT_GLOBALS: &[NsEntry] = &[")
    out.extend(entry(name, g[name]) for name in sorted(g))
    out.append("];")
    out.append("")
    b = vars(builtins)
    out.append("/// The `builtins` module, sorted by name (`eval`'s last scope).")
    out.append("pub(crate) static BUILTINS: &[NsEntry] = &[")
    out.extend(entry(name, b[name]) for name in sorted(b))
    out.append("];")
    out.append("")
    out.append("/// `keyword.kwlist`.")
    out.append("pub(crate) static KEYWORDS: &[&str] = &[")
    out.extend(f"    {rust_str(k)}," for k in keyword.kwlist)
    out.append("];")
    out.append("")
    out.append("/// The names `unicodedata.lookup('GREEK SMALL LETTER ' + name)` finds,")
    out.append("/// upper-cased, sorted.")
    out.append("pub(crate) static GREEK_SMALL_LETTERS: &[&str] = &[")
    out.extend(f"    {rust_str(k)}," for k in greek_suffixes())
    out.append("];")
    out.append("")
    maybe = nfc_maybe()
    for const, doc, pred in [
        ("SPACE_RANGES", "`str.isspace`", str.isspace),
        ("DIGIT_RANGES", "`str.isdigit`", str.isdigit),
        ("NONPRINTABLE_RANGES", "not `str.isprintable`", lambda c: not c.isprintable()),
        ("XID_START_RANGES", "`c.isidentifier()` (XID_Start and `_`)", str.isidentifier),
        ("XID_CONTINUE_RANGES", "`('a' + c).isidentifier()` (XID_Continue)",
         lambda c: ("a" + c).isidentifier()),
        ("NFKC_UNSAFE_RANGES",
         "identifier characters a name may not keep under NFKC: changed by it, "
         "combining, or composing with what precedes them",
         lambda c: ("a" + c).isidentifier() and (
             unicodedata.normalize("NFKC", c) != c or unicodedata.combining(c) != 0
             or ord(c) in maybe)),
    ]:
        rs = ranges(pred)
        out.append(f"/// The code point ranges of {doc} (inclusive).")
        out.append(f"pub(crate) static {const}: &[(u32, u32)] = &[")
        out.extend(f"    ({lo:#x}, {hi:#x})," for lo, hi in rs)
        out.append("];")
        out.append("")
    out.append("/// The modelled classes (by `__name__`) whose instances are callable.")
    out.append("pub(crate) static CALLABLE_CLASSES: &[&str] = &[")
    out.extend(f"    {rust_str(n)}," for n in callable_classes())
    out.append("];")
    out.append("")
    return out


if __name__ == "__main__":
    OUT.write_text("\n".join(lines()))
    # Format like the rest of the crate, so `cargo fmt` leaves it alone.
    subprocess.run(["rustfmt", "--edition", "2024", str(OUT)], check=True)
    print(f"wrote {OUT}")
