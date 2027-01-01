//! What SymPy's code and its tests take from Python's `functools`, `math`, `textwrap`,
//! `typing` and `io`.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::{HashMap, HashSet};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::core::pickle;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, type_error};
use crate::parsing::matplotlib;
use crate::parsing::pyobj::Obj;
use crate::parsing::stringio::StringIO;
use crate::parsing::utilities::textwrap;
use crate::places::{Places, places};

use super::glue;
use super::items;
use super::methods::int;

/// `inspect.signature` of the functions that `print_function` made.
static SIGNATURE: &str = "
class _empty:
    pass

class _ParameterKind:
    def __init__(self, name, value):
        self.name = name
        self.value = value

    def __eq__(self, other):
        return self.value == (other.value if isinstance(other, _ParameterKind) else other)

    def __hash__(self):
        return hash(self.value)

    def __str__(self):
        return self.name

    def __repr__(self):
        return '<_ParameterKind.' + self.name + ': ' + str(self.value) + '>'

class Parameter:
    POSITIONAL_ONLY = _ParameterKind('POSITIONAL_ONLY', 0)
    POSITIONAL_OR_KEYWORD = _ParameterKind('POSITIONAL_OR_KEYWORD', 1)
    VAR_POSITIONAL = _ParameterKind('VAR_POSITIONAL', 2)
    KEYWORD_ONLY = _ParameterKind('KEYWORD_ONLY', 3)
    VAR_KEYWORD = _ParameterKind('VAR_KEYWORD', 4)
    empty = _empty

    def __init__(self, name, kind, *, default=_empty, annotation=_empty):
        self.name = name
        self.kind = kind
        self.default = default
        self.annotation = annotation

    def __str__(self):
        text = self.name
        if self.default is not _empty:
            text += '=' + repr(self.default)
        if self.kind == 2:
            text = '*' + text
        elif self.kind == 4:
            text = '**' + text
        return text

    def __repr__(self):
        return '<Parameter \"' + str(self) + '\">'

class Signature:
    empty = _empty

    def __init__(self, parameters=None, *, return_annotation=_empty):
        self.parameters = {p.name: p for p in parameters or ()}
        self.return_annotation = return_annotation

    def __str__(self):
        result = []
        slash = False
        star = True
        for p in self.parameters.values():
            if p.kind == 0:
                slash = True
            elif slash:
                result.append('/')
                slash = False
            if p.kind == 2:
                star = False
            elif p.kind == 3 and star:
                result.append('*')
                star = False
            result.append(str(p))
        if slash:
            result.append('/')
        return '(' + ', '.join(result) + ')'

    def __repr__(self):
        return '<Signature ' + str(self) + '>'

def of_function(rows):
    kinds = [Parameter.POSITIONAL_ONLY, Parameter.POSITIONAL_OR_KEYWORD, Parameter.VAR_POSITIONAL,
             Parameter.KEYWORD_ONLY, Parameter.VAR_KEYWORD]
    return Signature([Parameter(name, kinds[kind], default=default[0] if default else _empty)
                      for name, kind, default in rows])

def of_printer(settings):
    return Signature([Parameter('expr', Parameter.POSITIONAL_OR_KEYWORD)]
                     + [Parameter(k, Parameter.KEYWORD_ONLY, default=v) for k, v in settings.items()])
";

/// The class `inspect.name`.
pub(in crate::parsing) fn inspect_class(name: &str) -> Obj {
    glue::defined(SIGNATURE, name)
}

/// `preview(expr, output, viewer, ...)` without the program `latex`, which
/// SymPy needs for it.
fn preview(mut args: Args) -> Result<Obj, Args> {
    const OWN: [&str; 9] = [
        "output",
        "viewer",
        "euler",
        "packages",
        "filename",
        "outputbuffer",
        "preamble",
        "dvioptions",
        "extra_preamble",
    ];
    crate::ctx::need_files();
    let path = std::env::var_os("PATH").unwrap_or_default();
    let program = |name: &str| std::env::split_paths(&path).any(|d| d.join(name).exists());
    let (own, settings): (Vec<_>, Vec<_>) =
        (args.kw.iter().cloned()).partition(|(k, _)| OWN.contains(&k.as_str()));
    let given = |name: &str| {
        let v = own.iter().find(|(k, _)| k == name).map(|(_, v)| v);
        v.filter(|v| !matches!(v, Obj::None))
    };
    let viewer = match given("viewer") {
        Some(Obj::Str(v)) => Some(v.to_string()),
        _ => None,
    };
    // (the text is written to a file `outputTexFile` first)
    let simple = args.pos.len() == 1
        && given("viewer").is_none_or(|v| matches!(v, Obj::Str(_) | Obj::Entry(_)))
        && given("output").is_none_or(|v| matches!(v, Obj::Str(_)))
        && (given("preamble").is_none() || given("extra_preamble").is_none())
        && !settings
            .iter()
            .any(|(k, _)| k == "outputTexFile" || k == "fontsize");
    if !simple || program("latex") {
        return Err(args);
    }
    match viewer.as_deref() {
        None => {}
        Some("file") if given("filename").is_none() => raise(
            ErrorKind::ValueError,
            "filename has to be specified if viewer=\"file\"",
        ),
        Some("BytesIO") if given("outputbuffer").is_none() => raise(
            ErrorKind::ValueError,
            "outputbuffer has to be a BytesIO compatible object if viewer=\"BytesIO\"",
        ),
        Some("file" | "BytesIO") => {}
        Some(v) if !program(v) => return Err(args),
        Some(_) => {}
    }
    // (it makes the text first)
    let latex = dispatch::object("sympy.latex", false);
    dispatch::call(&latex, std::mem::take(&mut args.pos), settings);
    raise(ErrorKind::RuntimeError, "latex program is not installed")
}

static FUNCTOOLS: &str = "
from functools import update_wrapper
def partial(func, *args, **keywords):
    def newfunc(*fargs, **fkeywords):
        return func(*args, *fargs, **{**keywords, **fkeywords})
    return newfunc

def lru_cache(maxsize=128, typed=False):
    def decorating_function(user_function):
        known = {}
        hits = misses = 0
        mark = object()
        most = 128 if callable(maxsize) else maxsize
        if most is not None and most < 0:
            most = 0

        def wrapper(*args, **kwds):
            nonlocal hits, misses
            key = args
            if kwds:
                key = (mark, args, tuple(kwds.items()))
            if typed:
                key = (mark, key, tuple([type(a) for a in args]), tuple([type(a) for a in kwds.values()]))
            if key in known:
                hits += 1
                if most is not None:
                    known[key] = known.pop(key)
                return known[key]
            misses += 1
            value = user_function(*args, **kwds)
            if most != 0:
                if most is not None and len(known) >= most and key not in known:
                    del known[next(iter(known))]
                known[key] = value
            return value

        def cache_info():
            from collections import namedtuple
            info = namedtuple('CacheInfo', ['hits', 'misses', 'maxsize', 'currsize'])
            return info(hits, misses, most, len(known))

        def cache_clear():
            nonlocal hits, misses
            known.clear()
            hits = misses = 0

        update_wrapper(wrapper, user_function)
        wrapper.cache_info = cache_info
        wrapper.cache_clear = cache_clear
        wrapper.cache_parameters = lambda: {'maxsize': most, 'typed': typed}
        return wrapper
    if callable(maxsize):
        return decorating_function(maxsize)
    return decorating_function

def _known(user_function):
    known = {}
    def wrapper(*args, **kwds):
        key = (args, tuple(kwds.items()))
        if key not in known:
            known[key] = user_function(*args, **kwds)
        return known[key]
    return wrapper

def singledispatch(func):
    registry = {object: func}

    def dispatch(cls):
        found = [c for c in registry if issubclass(cls, c)]
        for c in found:
            if all(issubclass(c, d) for d in found):
                return registry[c]
        raise RuntimeError('Ambiguous dispatch')

    def register(cls, func=None):
        if func is None:
            if isinstance(cls, type):
                return lambda f: register(cls, f)
            func = cls
            cls = next(iter(func.__annotations__.values()))
        registry[cls] = func
        return func

    def wrapper(*args, **kw):
        if not args:
            raise TypeError(func.__name__ + ' requires at least 1 positional argument')
        return dispatch(type(args[0]))(*args, **kw)

    update_wrapper(wrapper, func)
    wrapper.register = register
    wrapper.dispatch = dispatch
    wrapper.registry = registry
    return wrapper

def cache(user_function):
    return lru_cache(maxsize=None)(user_function)

def wraps(wrapped):
    def decorator(wrapper):
        return update_wrapper(wrapper, wrapped)
    return decorator

def cacheit(func):
    cfunc = _known(func)

    @wraps(func)
    def wrapper(*args, **kwargs):
        try:
            retval = cfunc(*args, **kwargs)
        except TypeError as e:
            if not e.args or not e.args[0].startswith('unhashable type:'):
                raise
            retval = func(*args, **kwargs)
        return retval
    return wrapper
";

/// `cmp_to_key`: the object of its own class, as in Python's own version.
static COMPARE: &str = "
def cmp_to_key(mycmp):
    class K:
        def __init__(self, obj):
            self.obj = obj

        def __lt__(self, other):
            return mycmp(self.obj, other.obj) < 0

        def __gt__(self, other):
            return mycmp(self.obj, other.obj) > 0

        def __eq__(self, other):
            return mycmp(self.obj, other.obj) == 0

        def __le__(self, other):
            return mycmp(self.obj, other.obj) <= 0

        def __ge__(self, other):
            return mycmp(self.obj, other.obj) >= 0
    return K
";

/// The classes of `collections`, as its Python code has them.
static COLLECTIONS: &str = "
class defaultdict(dict):
    def __init__(self, default_factory=None, *args, **kwds):
        self.default_factory = default_factory
        dict.__init__(self, *args, **kwds)

    def __missing__(self, key):
        if self.default_factory is None:
            raise KeyError(key)
        value = self.default_factory()
        self[key] = value
        return value

    def __repr__(self):
        return 'defaultdict(%r, %r)' % (self.default_factory, dict(self))

    def copy(self):
        return defaultdict(self.default_factory, self)

class OrderedDict(dict):
    def __repr__(self):
        if not self:
            return 'OrderedDict()'
        return 'OrderedDict(%r)' % (dict(self),)

    def copy(self):
        return OrderedDict(self)

    def move_to_end(self, key, last=True):
        value = self.pop(key)
        rest = [] if last else list(self.items())
        for k, v in rest:
            del self[k]
        self[key] = value
        for k, v in rest:
            self[k] = v

    def popitem(self, last=True):
        if not len(self):
            raise KeyError('dictionary is empty')
        key = list(self)[-1 if last else 0]
        return key, self.pop(key)

class Counter(dict):
    def __init__(self, iterable=None, **kwds):
        dict.__init__(self)
        self.update(iterable, **kwds)

    def __missing__(self, key):
        return 0

    def update(self, iterable=None, **kwds):
        if iterable is not None:
            if isinstance(iterable, dict):
                for elem, count in iterable.items():
                    self[elem] = count + self.get(elem, 0)
            else:
                if self or type(self) is not Counter:
                    for elem in iterable:
                        self[elem] = self.get(elem, 0) + 1
                else:
                    # (a plain dict is faster)
                    counts = {}
                    for elem in iterable:
                        counts[elem] = counts.get(elem, 0) + 1
                    dict.update(self, counts)
        if kwds:
            self.update(kwds)

    def subtract(self, iterable=None, **kwds):
        for elem, count in Counter(iterable, **kwds).items():
            self[elem] = self.get(elem, 0) - count

    def most_common(self, n=None):
        ordered = sorted(self.items(), key=lambda item: item[1], reverse=True)
        return ordered if n is None else ordered[:n]

    def elements(self):
        for elem, count in self.items():
            for i in range(count):
                yield elem

    def total(self):
        return sum(self.values())

    def copy(self):
        return Counter(self)

    def __repr__(self):
        if not self:
            return 'Counter()'
        return 'Counter(%r)' % (dict(self.most_common()),)

    def __add__(self, other):
        result = Counter()
        for elem in list(self) + [e for e in other if e not in self]:
            count = self[elem] + other[elem]
            if count > 0:
                result[elem] = count
        return result

    def __sub__(self, other):
        result = Counter()
        for elem in list(self) + [e for e in other if e not in self]:
            count = self[elem] - other[elem]
            if count > 0:
                result[elem] = count
        return result

class deque(list):
    def __init__(self, iterable=(), maxlen=None):
        self.maxlen = maxlen
        list.__init__(self)
        self.extend(iterable)

    def append(self, x):
        list.append(self, x)
        if self.maxlen is not None and len(self) > self.maxlen:
            list.pop(self, 0)

    def appendleft(self, x):
        list.insert(self, 0, x)
        if self.maxlen is not None and len(self) > self.maxlen:
            list.pop(self)

    def extend(self, iterable):
        for x in iterable:
            self.append(x)

    def extendleft(self, iterable):
        for x in iterable:
            self.appendleft(x)

    def pop(self):
        return list.pop(self)

    def popleft(self):
        return list.pop(self, 0)

    def rotate(self, n=1):
        for i in range(n % len(self) if self else 0):
            self.appendleft(self.pop())

    def __repr__(self):
        if self.maxlen is None:
            return 'deque(%r)' % (list(self),)
        return 'deque(%r, maxlen=%r)' % (list(self), self.maxlen)

def namedtuple(typename, field_names, *, rename=False, defaults=None, module=None):
    if isinstance(field_names, str):
        field_names = field_names.replace(',', ' ').split()
    names = tuple(map(str, field_names))
    given = dict(zip(names[len(names) - len(defaults or ()):], defaults or ()))

    class Named(tuple):
        _fields = names
        _field_defaults = given

        def __new__(cls, *args, **kwds):
            if len(args) == len(names) and not kwds:
                return tuple.__new__(cls, args)
            values = list(args)
            if len(values) > len(names):
                raise TypeError('too many arguments')
            for name in names[len(values):]:
                if name in kwds:
                    values.append(kwds.pop(name))
                elif name in given:
                    values.append(given[name])
                else:
                    raise TypeError('missing argument: ' + name)
            if kwds:
                raise TypeError('unexpected keyword argument')
            return tuple.__new__(cls, values)

        def __repr__(self):
            text = ', '.join('%s=%r' % (n, x) for n, x in zip(names, self))
            return self.__class__.__name__ + '(' + text + ')'

        def _asdict(self):
            return dict(zip(names, self))

        def _replace(self, **kwds):
            return self.__class__(*[kwds.pop(n, x) for n, x in zip(names, self)])

        @classmethod
        def _make(cls, iterable):
            return cls(*iterable)
    Named.__name__ = typename
    for i, name in enumerate(names):
        setattr(Named, name, property(lambda self, i=i: self[i]))
    return Named
";

/// The class or function `path` of these modules, if it is written in
/// Python.
pub(crate) fn python_object(path: &str) -> Option<Obj> {
    thread_local! {
        /// The paths that are not. (Every call by name asks.)
        static OTHERS: RefCell<crate::expr::NameMap<String, ()>> = RefCell::default();
    }
    if matplotlib::on()
        && let Some((module, name)) = path.rsplit_once('.')
        && let Some(o) = matplotlib::sympy(module, name)
    {
        return Some(o);
    }
    if OTHERS.with_borrow(|o| o.contains_key(path)) {
        return None;
    }
    let source = source_of(path);
    if source.is_none() {
        OTHERS.with_borrow_mut(|o| o.insert(path.to_string(), ()));
    }
    let (module, source, name) = source?;
    // (a class knows its module)
    let home = helpers(module).filter(|h| std::ptr::eq(*h, source));
    let made = glue::defined_in(home.map_or("", |_| module), source, name);
    if path == "collections.deque" {
        super::classes::note_deque(&made);
    }
    Some(made)
}

/// Whether [`rest`] may have something for this function.
pub(in crate::parsing) fn may_have_rest(target: &str) -> bool {
    const OF: [&str; 11] = [
        "codegen.ast.aug_assign",
        "crypto.crypto.",
        "logic.algorithms.dpll.",
        "logic.boolalg.",
        "logic.inference.pl_true",
        "plotting.plot.check_arguments",
        "plotting.utils._check_arguments",
        "utilities.iterables._partition",
        "utilities.iterables.reshape",
        "utilities.iterables.take",
        "utilities.misc.",
    ];
    let path = target.strip_prefix("sympy.");
    path.is_some_and(|path| OF.iter().any(|of| path.starts_with(of)))
}

/// SymPy's source of a function that is written in Rust, for arguments that
/// the Rust version cannot take.
pub(in crate::parsing) fn rest(target: &str) -> Option<Obj> {
    let (module, name) = target.rsplit_once('.')?;
    python_object(&format!("{module}#rest.{name}"))
}

/// The class or function `name` alone, from a source of nothing but classes
/// and functions.
fn definition(source: &'static str, name: &str) -> Option<&'static str> {
    let starts = || {
        let lines = source.match_indices('\n').map(|(i, _)| i + 1);
        lines.filter(|i| {
            ["class ", "def "]
                .iter()
                .any(|d| source[*i..].starts_with(d))
        })
    };
    let start = starts().find(|i| {
        let (_, rest) = source[*i..].split_once(' ').expect("a name follows");
        rest.strip_prefix(name)
            .is_some_and(|r| r.starts_with(['(', ':']))
    })?;
    let end = starts().find(|i| *i > start).unwrap_or(source.len());
    // (with the end of the line before it)
    Some(&source[start - 1..end])
}

/// The module, the source that defines it there, and the name.
fn source_of(path: &str) -> Option<(&str, &'static str, &str)> {
    let (module, name) = path.rsplit_once('.')?;
    let source = match module {
        "collections" if name == "ChainMap" => STANDARD,
        // (none of them needs another, so only this one is read)
        "collections" => definition(COLLECTIONS, name).unwrap_or(COLLECTIONS),
        "collections.abc" if matches!(name, "SetMethods" | "MappingMethods") => STANDARD,
        "re" => super::regex::SOURCE,
        "functools" | "_functools" if name == "cmp_to_key" => COMPARE,
        "fractions" | "decimal" => STANDARD,
        "random" if name == "Random" => STANDARD,
        "io" | "_io" if name == "BytesIO" => STANDARD,
        "operator" | "_operator" if name.ends_with("getter") || name == "methodcaller" => STANDARD,
        "bisect" | "_bisect" | "heapq" | "_heapq" => STANDARD,
        "mpmath.libmp" | "mpmath.libmp.libmpf" if name == "to_rational" => STANDARD,
        "_thread" | "threading" | "_threading_local" if matches!(name, "_local" | "local") => {
            STANDARD
        }
        "pytest" if matches!(name, "approx" | "importorskip" | "raises") => STANDARD,
        "types" if name == "SimpleNamespace" => STANDARD,
        "tempfile" if matches!(name, "TemporaryDirectory" | "NamedTemporaryFile") => STANDARD,
        "enum" if name == "auto" => STANDARD,
        "hypothesis" | "hypothesis.strategies" => include_str!("hypothesis.py"),
        "os" if name == "walk" => STANDARD,
        "lark" | "lark.lexer" if name == "Token" => STANDARD,
        "functools" if matches!(name, "cached_property" | "total_ordering") => STANDARD,
        "string" if name == "Template" => STANDARD,
        "dataclasses"
            if matches!(
                name,
                "dataclass"
                    | "field"
                    | "Field"
                    | "FrozenInstanceError"
                    | "asdict"
                    | "astuple"
                    | "replace"
                    | "is_dataclass"
                    | "fields"
            ) =>
        {
            STANDARD
        }
        "textwrap" if matches!(name, "wrap" | "fill" | "indent") => STANDARD,
        "sympy.core.power" if name == "power" => OBJECTS,
        "sympy.core.add" if name == "add" => OBJECTS,
        "sympy.core.mul" if name == "mul" => OBJECTS,
        "sympy.core.operations" if name == "AssocOpDispatcher" => OBJECTS,
        "sympy.core.cache" if name == "lazy_function" => OBJECTS,
        "sympy.core.containers" if name == "OrderedSet" => OBJECTS,
        "sympy.core.decorators" if name == "_sympifyit" => OBJECTS,
        "sympy.interactive.session" if name == "int_to_Integer" => OBJECTS,
        "sympy.strategies.util" | "sympy.strategies.traverse"
            if matches!(name, "basic_fns" | "expr_fns") =>
        {
            OBJECTS
        }
        "sympy.testing.quality_unicode" => include_str!("quality_unicode.py"),
        "fnmatch" if name != "translate" => STANDARD,
        "keyword" if name == "iskeyword" => STANDARD,
        "sympy.integrals.meijerint" if matches!(name, "_create_lookup_table" | "_mytype") => {
            include_str!("meijerint.py")
        }
        "sympy.utilities.memoization" => OBJECTS,
        "sympy.parsing.sympy_parser" if matches!(name, "ParenthesisGroup" | "AppliedFunction") => {
            OBJECTS
        }
        "sympy.polys.polyutils" if name == "PicklableWithSlots" => OBJECTS,
        "sympy.polys.monomials" if name.starts_with("MonomialOps__") => OBJECTS,
        "sympy.polys.matrices.dense" if name == "_irref_of_numbers" => OBJECTS,
        "sympy.utilities.decorator"
            if matches!(name, "deprecated" | "no_attrs_in_subclass" | "public") =>
        {
            OBJECTS
        }
        _ => helpers(module)?,
    };
    (names(source).contains(name)).then_some((module, source, name))
}

/// The names that a source defines at its top level: `class x(`, `def x(`,
/// `x = `, `x: `. Every call of a function by its name asks for them.
fn names(source: &'static str) -> Rc<HashSet<&'static str>> {
    thread_local! {
        static NAMES: RefCell<HashMap<*const u8, Rc<HashSet<&'static str>>>> =
            RefCell::default();
    }
    if let Some(names) = NAMES.with_borrow(|n| n.get(&source.as_ptr()).cloned()) {
        return names;
    }
    let name = |line: &'static str| {
        let line = (line.strip_prefix("class ").or(line.strip_prefix("def "))).unwrap_or(line);
        let end = line.find(|c: char| c != '_' && !c.is_alphanumeric())?;
        let (name, rest) = line.split_at(end);
        ["(", ":", " ="]
            .iter()
            .any(|end| rest.starts_with(end))
            .then_some(name)
    };
    // (the first line of a source is a comment or empty)
    let names = Rc::new(
        source
            .split('\n')
            .skip(1)
            .filter_map(name)
            .collect::<HashSet<_>>(),
    );
    NAMES.with_borrow_mut(|n| n.insert(source.as_ptr(), names.clone()));
    names
}

/// The helpers that `oracle/gen_tables_sources.py` took from this module.
fn helpers(module: &str) -> Option<&'static str> {
    let part = |i: usize| {
        let end = MODULES.get(i + 1).map_or(SOURCES.len(), |end| *end);
        // (each part starts with `#: module` and goes up to the next)
        let part = &SOURCES[MODULES[i] + 3..end];
        part.split_at(part.find('\n').expect("a line"))
    };
    let at = MODULES.partition_point(|start| {
        let name = SOURCES[start + 3..].split('\n').next();
        name.is_some_and(|name| name < module)
    });
    (at < MODULES.len())
        .then(|| part(at))
        .filter(|(name, _)| *name == module)
        .map(|(_, source)| source)
}

/// Where the part of each module starts in [`SOURCES`], in the order of their
/// names. The compiler finds them, for a search costs the first call 0.7 ms.
static MODULES: [usize; module_starts::<0>().1] = module_starts().0;

/// The first `N` places where a line starts with `#: `, and how many there are.
#[allow(long_running_const_eval)] // (0.3 MB of text)
const fn module_starts<const N: usize>() -> ([usize; N], usize) {
    let text = SOURCES.as_bytes();
    let (mut starts, mut count, mut i) = ([0; N], 0, 0);
    while i + 2 < text.len() {
        let line = i == 0 || text[i - 1] == b'\n';
        if line && text[i] == b'#' && text[i + 1] == b':' && text[i + 2] == b' ' {
            if count < N {
                starts[count] = i;
            }
            count += 1;
        }
        i += 1;
    }
    (starts, count)
}

/// Whether [`SOURCES`] has a method of this name (`GeometryEntity__is_similar`).
pub(crate) fn is_method_name(name: &str) -> bool {
    let hit = METHOD_NAMES.find(name, |i| {
        let (at, len) = METHODS[i];
        match (at as usize).checked_sub(SOURCES.len()) {
            None => &SOURCES[at as usize..][..len as usize],
            Some(at) => &OBJECTS[at..][..len as usize],
        }
    });
    hit.is_some() || matplotlib::on() && matplotlib::is_method_of_sympy(name)
}

/// Where the names of the methods are in [`SOURCES`] and, behind them, in
/// [`OBJECTS`], and how long they are; and how many there are.
const FOUND: ([(u32, u32); 256], usize) = methods();
static METHODS: [(u32, u32); 256] = FOUND.0;

static METHOD_NAMES: Places<512> = {
    let (methods, count) = FOUND;
    places!(512; i < count => {
        let (at, len) = methods[i];
        let (text, at) = if (at as usize) < SOURCES.len() {
            (SOURCES, at as usize)
        } else {
            (OBJECTS, at as usize - SOURCES.len())
        };
        text.split_at(at).1.split_at(len as usize).0
    })
};

/// The names of methods (`b` of a line `def a__b(`), and how many there are:
/// at most `N`.
#[allow(long_running_const_eval)]
const fn methods<const N: usize>() -> ([(u32, u32); N], usize) {
    let (mut found, mut count, mut before) = ([(0, 0); N], 0, 0);
    let mut texts: &[&str] = &[SOURCES, OBJECTS];
    while let [text, more @ ..] = texts {
        let text = text.as_bytes();
        let mut i = 0;
        while i + 5 < text.len() {
            let word = text[i] == b'\n' && text[i + 1] == b'd' && text[i + 2] == b'e';
            if word && text[i + 3] == b'f' && text[i + 4] == b' ' {
                i += 5;
                let mut start = 0;
                while text[i] != b'(' {
                    if start == 0 && text[i] == b'_' && text[i + 1] == b'_' {
                        start = i + 2;
                        i += 1;
                    }
                    i += 1;
                }
                if start != 0 {
                    found[count] = ((before + start) as u32, (i - start) as u32);
                    count += 1;
                }
            } else {
                i += 1;
            }
        }
        before += text.len();
        texts = more;
    }
    (found, count)
}

static SOURCES: &str = include_str!("generated_sources.py");
static STANDARD: &str = include_str!("standard.py");
static OBJECTS: &str = include_str!("sympy_objects.py");

/// A number of the classes in [`STANDARD`].
pub(crate) enum StandardNumber {
    Fraction(Expr),
    /// The value, `None` for an infinity or a NaN, and `str(self)`.
    Decimal(Option<Expr>, String),
}

pub(crate) fn standard_number(o: &Obj) -> Option<StandardNumber> {
    let c = super::classes::class_of(o)?;
    let name = &*c.name;
    if !matches!(name, "Fraction" | "Decimal") {
        return None;
    }
    let Obj::Run(p) = glue::defined(STANDARD, name) else {
        return None;
    };
    if !p.class().is_some_and(|p| Rc::ptr_eq(p, &c)) {
        return None;
    }
    let get = |method: &str| dispatch::method(o, method, vec![], vec![]);
    let value = || {
        let [Obj::Int(p), Obj::Int(q)] = &*dispatch::iterate(&get("as_integer_ratio")) else {
            unreachable!("two ints");
        };
        Expr::rational(p.clone(), q.clone())
    };
    Some(match name {
        "Fraction" => StandardNumber::Fraction(value()),
        _ => StandardNumber::Decimal(
            get("is_finite").truthy().then(value),
            super::methods::text(o, "str"),
        ),
    })
}

static CONTEXTLIB: &str = "
class _GeneratorContextManager:
    def __init__(self, func, args, kwds):
        self.gen = func(*args, **kwds)

    def __enter__(self):
        return next(self.gen)

    def __exit__(self, typ, value, traceback):
        if typ is not None:
            try:
                self.gen.throw(value)
            except StopIteration as exc:
                return exc is not value
            raise RuntimeError('generator didn\\'t stop after throw()')
        try:
            next(self.gen)
        except StopIteration:
            return False
        raise RuntimeError('generator didn\\'t stop')

class suppress:
    def __init__(self, *exceptions):
        self._exceptions = exceptions

    def __enter__(self):
        pass

    def __exit__(self, exctype, excinst, exctb):
        return exctype is not None and issubclass(exctype, self._exceptions)

def contextmanager(func):
    def helper(*args, **kwds):
        return _GeneratorContextManager(func, args, kwds)
    return helper
";

/// Functions of SymPy that have only Python's own in them.
/// Classes whose objects Rust has or raises itself: only a call of the class
/// by its name runs the source.
const REGISTRY: &str = "
from sympy.core.sympify import sympify


class SingletonRegistry:
    __call__ = staticmethod(sympify)

    def __init__(self):
        self._classes_to_install = {}

    def register(self, cls):
        self._classes_to_install[cls.__name__] = cls

    def __getattr__(self, name):
        if name not in self._classes_to_install:
            raise AttributeError(
                \"Attribute '%s' was not installed on SymPy registry %s\" % (
                name, self))
        class_to_install = self._classes_to_install[name]
        value_to_install = class_to_install()
        self.__setattr__(name, value_to_install)
        del self._classes_to_install[name]
        return value_to_install

    def __repr__(self):
        return \"S\"
";
const NOT_EXACT: &str = "
from sympy.polys.polyerrors import BasePolynomialError
from sympy.printing.str import sstr


class ExactQuotientFailed(BasePolynomialError):
    def __init__(self, f, g, dom=None):
        self.f, self.g, self.dom = f, g, dom

    def __str__(self):
        if self.dom is None:
            return \"%s does not divide %s\" % (sstr(self.g), sstr(self.f))
        else:
            return \"%s does not divide %s in %s\" % (sstr(self.g), sstr(self.f), sstr(self.dom))

    def new(self, f, g):
        return self.__class__(f, g, self.dom)
";

static SYMPY: &str = "
from functools import wraps
from contextlib import contextmanager
from sympy.core import sympify
from sympy.core.parameters import global_parameters
from sympy.matrices import MatrixBase
from sympy.polys.polyconfig import setup
from sympy.utilities.iterables import iterable

class evaluate:
    def __init__(self, x):
        self.x = x
        self.old = []

    def __enter__(self):
        self.old.append(global_parameters.evaluate)
        global_parameters.evaluate = self.x

    def __exit__(self, exc_type, exc_val, exc_tb):
        global_parameters.evaluate = self.old.pop()

def allclose(A, B, rtol=1e-05, atol=1e-08):
    if len(A) != len(B):
        return False

    for x, y in zip(A, B):
        if abs(x-y) > atol + rtol * max(abs(x), abs(y)):
            return False
    return True

@contextmanager
def using(**kwargs):
    for k, v in kwargs.items():
        setup(k, v)

    yield

    for k in kwargs.keys():
        setup(k)

def threaded_factory(func, use_add):
    @wraps(func)
    def threaded_func(expr, *args, **kwargs):
        if isinstance(expr, MatrixBase):
            return expr.applyfunc(lambda f: func(f, *args, **kwargs))
        elif iterable(expr):
            try:
                return expr.__class__([func(f, *args, **kwargs) for f in expr])
            except TypeError:
                return expr
        else:
            expr = sympify(expr)

            if use_add and expr.is_Add:
                return expr.__class__(*[func(f, *args, **kwargs) for f in expr.args])
            elif expr.is_Relational:
                return expr.__class__(func(expr.lhs, *args, **kwargs),
                                      func(expr.rhs, *args, **kwargs))
            else:
                return func(expr, *args, **kwargs)

    return threaded_func

def threaded(func):
    return threaded_factory(func, True)

def xthreaded(func):
    return threaded_factory(func, False)
";

/// `copy.copy(o)` or `copy.deepcopy(o)`.
pub(crate) fn copy(o: &Obj, deep: bool) -> Obj {
    let part = |o: &Obj| if deep { copy(o, deep) } else { o.clone() };
    rsympy_num::limit::tick();
    match o {
        Obj::List(l) => Obj::list(l.borrow().iter().map(part).collect()),
        Obj::Tuple(t) => Obj::tuple(t.iter().map(part).collect()),
        Obj::Dict(d) => {
            let pairs = d.borrow();
            eval::new_dict(pairs.iter().map(|(k, v)| (part(k), part(v))).collect())
        }
        Obj::Set(v) => Obj::set(v.to_vec()),
        Obj::Array(a) => Obj::Array(Rc::new(RefCell::new(a.borrow().clone()))),
        Obj::Entry(e) if e.target == "object:SingletonRegistry" => pickle::copied(o, &part),
        o if crate::parsing::numpy::is_array(o) => dispatch::method(o, "copy", vec![], vec![]),
        // (it cannot change)
        Obj::Expr(_)
        | Obj::Int(_)
        | Obj::Float(_)
        | Obj::Bool(_)
        | Obj::Str(_)
        | Obj::Bytes(_)
        | Obj::None
        | Obj::FrozenSet(_)
        | Obj::Entry(_)
        | Obj::Domain(_)
        | Obj::Order(_)
        | Obj::Lambda(_) => o.clone(),
        Obj::Elem(e) => Obj::Elem(Rc::new((**e).clone())),
        Obj::Dmp(p) => Obj::Dmp(Rc::new((**p).clone())),
        Obj::Py(p) if p.class() == crate::parsing::domainmatrix::DOMAIN_MATRIX => {
            dispatch::method(o, "copy", vec![], vec![])
        }
        o if crate::parsing::matobj::is_matrix(o) => dispatch::method(o, "copy", vec![], vec![]),
        o => pickle::copied(o, &part),
    }
}

const TYPING: &str = "
class TypeVar:
    def __init__(self, name, *constraints, bound=None):
        self.__name__ = name

    def __repr__(self):
        return '~' + self.__name__
";

/// `Enum.name`.
pub(super) fn enum_method(name: &str) -> Obj {
    glue::defined(STANDARD, &format!("_enum{name}"))
}

/// `functools.partial(f, *args)`.
pub(crate) fn partial(f: Obj, args: Vec<Obj>) -> Obj {
    let all = [vec![f], args].concat();
    eval::call(&glue::defined(FUNCTOOLS, "partial"), all, vec![])
}

/// `sympy.core.cache.cacheit(f)`.
pub(in crate::parsing) fn cacheit(f: &Obj) -> Obj {
    let decorator = glue::defined(FUNCTOOLS, "cacheit");
    eval::call(&decorator, vec![f.clone()], vec![])
}

/// Calls of these functions.
pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if args.kw.is_empty()
        && let Some(name) = target.strip_prefix("re.")
        && let Some(v) = super::regex::direct(name, &args.pos)
    {
        return Ok(v);
    }
    if let Some(f) = python_object(target) {
        return Ok(eval::call(&f, args.pos, args.kw));
    }
    if let ("sympy.core.cache.cacheit" | "sympy.core.cache.__cacheit.<locals>.func_wrapper", [f]) =
        (target, args.pos.as_slice())
    {
        return Ok(cacheit(f));
    }
    Ok(match target {
        "functools.partial"
        | "functools.singledispatch"
        | "functools.lru_cache"
        | "functools.cache"
        | "functools.wraps" => {
            let f = glue::defined(FUNCTOOLS, &target["functools.".len()..]);
            eval::call(&f, args.pos, args.kw)
        }
        "inspect.isclass" => {
            let [o] = args.bind(["object"], 1);
            Obj::Bool(o.expect("required").is_type())
        }
        "inspect.signature" => match args.pos.as_slice() {
            [Obj::Entry(e)] if matches!(e.target, "sympy.latex" | "sympy.printing.latex.latex") => {
                let settings = crate::parsing::printers::latex_defaults();
                eval::call(
                    &glue::defined(SIGNATURE, "of_printer"),
                    vec![settings],
                    vec![],
                )
            }
            [Obj::Lambda(f)] => eval::call(
                &glue::defined(SIGNATURE, "of_function"),
                vec![f.signature()],
                vec![],
            ),
            _ => return Err(args),
        },
        "sympy.printing.preview.preview" => return preview(args),
        "functools.update_wrapper" => {
            let [wrapper, wrapped] = args.bind(["wrapper", "wrapped"], 2);
            let wrapper = wrapper.expect("required");
            let wrapped = wrapped.expect("required");
            match &wrapper {
                Obj::Lambda(f) => f.wrap(&wrapped),
                Obj::Inst(_) => {
                    for name in ["__name__", "__doc__"] {
                        let v = dispatch::attribute(&wrapped, name);
                        super::classes::set_attribute(&wrapper, name, v);
                    }
                    super::classes::set_attribute(&wrapper, "__wrapped__", wrapped);
                }
                _ => not_ported("functools.update_wrapper of this"),
            }
            wrapper
        }
        "functools.reduce" | "_functools.reduce" => {
            args.no_more_keywords();
            let (f, over, first) = match args.pos.as_slice() {
                [f, over] => (f, over, None),
                [f, over, first] => (f, over, Some(first.clone())),
                _ => type_error("reduce expected 2 or 3 arguments"),
            };
            let mut over = items(over);
            let first = first
                .or_else(|| over.next())
                .unwrap_or_else(|| type_error("reduce() of empty iterable with no initial value"));
            over.fold(first, |a, b| eval::call(f, vec![a, b], vec![]))
        }
        "contextlib.contextmanager" | "contextlib.suppress" => eval::call(
            &glue::defined(CONTEXTLIB, &target["contextlib.".len()..]),
            args.pos,
            args.kw,
        ),
        // (what is computed is not kept)
        "sympy.core.cache.clear_cache" => Obj::None,
        "sympy.polys.polyconfig.using"
        | "sympy.testing.matrices.allclose"
        | "sympy.core.parameters.evaluate"
        | "sympy.utilities.decorator.threaded"
        | "sympy.utilities.decorator.xthreaded" => {
            let (module, name) = target.rsplit_once('.').expect("one of them");
            let f = glue::defined_in(module, SYMPY, name);
            eval::call(&f, args.pos, args.kw)
        }
        "sympy.core.singleton.SingletonRegistry" | "sympy.polys.polyerrors.ExactQuotientFailed" => {
            let (module, name) = target.rsplit_once('.').expect("one of them");
            let source = match name {
                "SingletonRegistry" => REGISTRY,
                _ => NOT_EXACT,
            };
            let class = glue::defined_in(module, source, name);
            eval::call(&class, args.pos, args.kw)
        }
        "sympy.utilities._compilation.availability.has_c"
        | "sympy.utilities._compilation.availability.has_cxx"
        | "sympy.utilities._compilation.availability.has_fortran" => Obj::Bool(false),
        "copy.copy" | "copy.deepcopy" => {
            let [o, _] = args.bind(["x", "memo"], 1);
            let o = o.expect("required");
            if matches!(&o, Obj::Inst(i) if i.path() == crate::parsing::objects::MPMATRIX) {
                return Ok(dispatch::method(&o, "copy", vec![], vec![]));
            }
            copy(&o, target == "copy.deepcopy")
        }
        "typing.TypeVar" => eval::call(&glue::defined(TYPING, "TypeVar"), args.pos, args.kw),
        "math.prod" => {
            let start = args.take("start").unwrap_or_else(|| int(1));
            let [over] = args.bind(["iterable"], 1);
            items(&over.expect("required")).fold(start, |a, b| dispatch::binary("*", &a, &b))
        }
        "math.isqrt" | "math.lcm" | "math.comb" | "math.perm" => {
            args.no_more_keywords();
            let name = target.strip_prefix("math.").expect("one of them");
            return crate::parsing::lambdify::math::call(name, args);
        }
        "textwrap.dedent" => {
            let [text] = args.bind(["text"], 1);
            match text {
                Some(Obj::Str(t)) => Obj::str(&textwrap::dedent(&t)),
                _ => type_error("expected string or bytes-like object"),
            }
        }
        "_io.StringIO" => match args.bind(["initial_value", "newline"], 0) {
            [None, None] => StringIO::object("", 0),
            [Some(Obj::Str(t)), None] => StringIO::object(&t, 0),
            _ => not_ported("this io.StringIO"),
        },
        "sympy.polys.specialpolys.f_polys" | "sympy.polys.specialpolys.w_polys" => {
            let name = target.rsplit('.').next().expect("a name");
            let f = glue::defined(include_str!("special_polys.py"), name);
            eval::call(&f, args.pos, args.kw)
        }
        "re._flag" | "re._names" | "re._spans" | "re._all" | "re._findall" | "re._sub" => {
            match super::regex::call(&target[3..], &args.pos) {
                Some(v) => v,
                None => type_error("expected string or bytes-like object"),
            }
        }
        _ if target.starts_with("re.")
            && let Some(f) = python_object(target) =>
        {
            eval::call(&f, args.pos, args.kw)
        }
        "sympy.plotting.backends.base_backend.unset_show" => Obj::None,
        _ => return Err(args),
    })
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::{FOUND, MODULES, OBJECTS, SOURCES, helpers, is_method_name};

    pub(crate) fn names_of_methods() {
        let functions = [SOURCES, OBJECTS].map(|s| s.split("\ndef ").skip(1));
        let before = |f: &'static str| f.split('(').next().unwrap();
        let functions = functions.into_iter().flatten().map(before);
        let names: Vec<_> = functions.filter_map(|f| f.split_once("__")).collect();
        assert_eq!(names.len(), FOUND.1);
        assert!(names.iter().all(|(_, name)| is_method_name(name)));
        assert!(!is_method_name("") && !is_method_name("subs_"));
    }

    pub(crate) fn helpers_of_every_module() {
        let mut parts = SOURCES.split("\n#: ").map(|p| p.trim_start_matches("#: "));
        assert_eq!(parts.clone().count(), MODULES.len());
        assert!(parts.clone().is_sorted_by_key(|p| p.lines().next()));
        assert!(parts.all(|p| {
            let (name, source) = p.split_once('\n').unwrap();
            helpers(name).unwrap().trim_end() == format!("\n{source}").trim_end()
        }));
        assert_eq!(helpers("sympy"), None);
        assert_eq!(helpers("sympy.zzz"), None);
    }
}
