//! The parts of Python's `os`, `shutil`, `tempfile`, `traceback`, `pickle`
//! and `inspect` that SymPy's own tests use, and SymPy's record of
//! the temporary files that they make.

use std::any::Any;
use std::cell::RefCell;
use std::path::{Component, Path, PathBuf};
use std::rc::{Rc, Weak};

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error, type_name};
use crate::parsing::ext::PyObject;
use crate::parsing::lambdify;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun::Function;
use crate::parsing::stringio::{STRING_IO, StringIO};

const MODULES: [&str; 20] = [
    "_thread",
    "builtins",
    "threading",
    "gc",
    "hypothesis",
    "hypothesis.strategies",
    "inspect",
    "lark",
    "lark.exceptions",
    "linecache",
    "os",
    "os.path",
    "pathlib",
    "pickle",
    "shutil",
    "sys",
    "tempfile",
    "time",
    "traceback",
    "types",
];

const FILES: &str = "sympy.testing.tmpfiles.TmpFileManager.";

/// A module of Python's own.
struct Module(&'static str);

/// The module with this name, if a part of it is here.
pub(in crate::parsing) fn module(name: &str) -> Option<Obj> {
    let name = MODULES.into_iter().find(|m| *m == name)?;
    Some(Obj::Py(Rc::new(Module(name))))
}

/// Whether this is the module `builtins`.
pub(in crate::parsing) fn is_builtins(o: &Obj) -> bool {
    matches!(o, Obj::Py(p) if p.as_any().downcast_ref::<Module>().is_some_and(|m| m.0 == "builtins"))
}

/// `inspect.ismodule(o)`.
pub(super) fn is_module(o: &Obj) -> bool {
    match o {
        o if crate::parsing::objects::module_name(o).is_some() => true,
        Obj::Py(p) => p.as_any().is::<Module>(),
        Obj::Entry(e) => lambdify::is_module(e.target),
        _ => false,
    }
}

impl PyObject for Module {
    fn class(&self) -> &'static str {
        "builtins.module"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        format!("Module_('{}')", self.0)
    }

    fn eq(&self, other: &Obj) -> bool {
        matches!(other, Obj::Py(p) if p.as_any().downcast_ref::<Module>().is_some_and(|m| m.0 == self.0))
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        Some(match (self.0, name) {
            ("sys", "stdout" | "__stdout__") => match STDOUT.with_borrow(Clone::clone) {
                Some(file) if name == "stdout" => file,
                _ => Obj::Py(Rc::new(Terminal)),
            },
            ("sys", "version_info") => {
                let numbers = [3, 13, 16].map(|n: i64| Obj::Int(n.into())).into_iter();
                Obj::tuple(
                    numbers
                        .chain([Obj::str("final"), Obj::Int(0.into())])
                        .collect(),
                )
            }
            ("sys", name) => not_ported(format!("sys.{name}")),
            ("linecache", "cache") => Obj::Py(Rc::new(LineCache)),
            ("inspect", "Parameter" | "Signature" | "_empty") => {
                crate::parsing::pyrun::library::inspect_class(name)
            }
            ("threading", "local") | ("_thread", "_local") => {
                crate::parsing::pyrun::library::python_object("threading._local")?
            }
            ("hypothesis", "strategies") => module("hypothesis.strategies")?,
            ("hypothesis" | "hypothesis.strategies", name) => {
                crate::parsing::pyrun::library::python_object(&format!("{}.{name}", self.0))
                    .unwrap_or_else(|| not_ported(format!("{}.{name}", self.0)))
            }
            ("lark", "exceptions") => module("lark.exceptions")?,
            (
                "lark" | "lark.exceptions",
                "UnexpectedCharacters" | "UnexpectedEOF" | "VisitError",
            ) => dispatch::object(&format!("lark.exceptions.{name}"), true),
            ("lark", "Token") => crate::parsing::pyrun::library::python_object("lark.lexer.Token")?,
            // (rsympy has only the parser for SymPy's grammar)
            ("lark" | "lark.exceptions", name) => not_ported(format!("{}.{name}", self.0)),
            ("os", "path") => module("os.path")?,
            ("os", "F_OK") => Obj::Int(0.into()),
            ("os" | "os.path", "sep") => Obj::str("/"),
            ("os" | "os.path", "pardir") => Obj::str(".."),
            ("os" | "os.path", "curdir") => Obj::str("."),
            ("os", "linesep") => Obj::str("\n"),
            ("io", "StringIO") => dispatch::object(STRING_IO, true),
            (module, name) => dispatch::object(&format!("{module}.{name}"), false),
        })
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        let f = self.attribute(name).expect("every name is one");
        dispatch::call(&f, args.pos, args.kw)
    }
}

thread_local! {
    /// What `sys.stdout` was set to.
    static STDOUT: RefCell<Option<Obj>> = const { RefCell::new(None) };
}

/// How many functions lambdify has made, and those that may still be in use.
type Lambdified = (usize, Vec<(usize, Weak<Function>)>);

thread_local! {
    /// The functions that `lambdify` made, each with its number.
    static LAMBDIFIED: RefCell<Lambdified> =
        const { RefCell::new((0, Vec::new())) };
}

/// Notes a function that `lambdify` made. (SymPy numbers them in the order
/// that they are made in, and takes one out of `linecache.cache` when it is
/// collected.)
pub(in crate::parsing) fn note_lambdified(f: &Rc<Function>) {
    LAMBDIFIED.with_borrow_mut(|(made, alive)| {
        *made += 1;
        alive.retain(|(_, f)| f.strong_count() > 0);
        alive.push((*made, Rc::downgrade(f)));
    });
}

/// The file that `lambdify` gives a function it makes.
fn lambdified_name(number: usize) -> String {
    format!("<lambdifygenerated-{number}>")
}

/// `linecache.cache`, of which only the functions of `lambdify` are known.
struct LineCache;

impl LineCache {
    fn find(item: &Obj) -> Option<Rc<Function>> {
        let Obj::Str(name) = item else {
            not_ported("a key of linecache.cache that is no string")
        };
        if !name.starts_with("<lambdifygenerated-") {
            not_ported("another file in linecache.cache");
        }
        LAMBDIFIED.with_borrow(|(_, alive)| {
            let found = alive.iter().find(|(n, _)| lambdified_name(*n) == **name);
            found.and_then(|(_, f)| f.upgrade())
        })
    }
}

impl PyObject for LineCache {
    fn class(&self) -> &'static str {
        "builtins.dict"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of linecache.cache")
    }

    fn eq(&self, _: &Obj) -> bool {
        not_ported("comparing linecache.cache")
    }

    fn contains(&self, item: &Obj) -> Option<bool> {
        Some(LineCache::find(item).is_some())
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        let Some(f) = LineCache::find(idx) else {
            raise(
                ErrorKind::KeyError,
                crate::py::repr_str(&text(Some(idx.clone()))),
            )
        };
        let source = f.source.as_ref().expect("lambdify gave it one");
        let lines = source.split_inclusive('\n').map(Obj::str).collect();
        Obj::tuple(vec![
            Obj::Int((source.chars().count() as i64).into()),
            Obj::None,
            Obj::list(lines),
            idx.clone(),
        ])
    }
}

/// The `sys.stdout` that Python starts with.
struct Terminal;

impl PyObject for Terminal {
    fn class(&self) -> &'static str {
        "_io.TextIOWrapper"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of sys.stdout")
    }

    fn eq(&self, other: &Obj) -> bool {
        matches!(other, Obj::Py(p) if p.as_any().is::<Terminal>())
    }

    fn truthy(&self) -> bool {
        true
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        match name {
            "write" => {
                let [s] = args.bind(["s"], 1);
                let s = text(s);
                crate::parsing::pyrun::print_out(&s);
                Obj::Int((s.chars().count() as i64).into())
            }
            "flush" => Obj::None,
            _ => not_ported(format!("sys.stdout.{name}")),
        }
    }
}

/// `sys.stdout = file`; false for another module or name.
pub(in crate::parsing) fn set_attribute(o: &Obj, name: &str, v: &Obj) -> bool {
    let sys = matches!(o, Obj::Py(p) if p.as_any().downcast_ref::<Module>().is_some_and(|m| m.0 == "sys"));
    if !sys || name != "stdout" {
        return false;
    }
    let first = matches!(v, Obj::Py(p) if p.as_any().is::<Terminal>());
    STDOUT.set((!first).then(|| v.clone()));
    true
}

/// Writes to what `sys.stdout` was set to; false if it was not.
pub(in crate::parsing) fn write_out(text: &str) -> bool {
    let Some(file) = STDOUT.with_borrow(Clone::clone) else {
        return false;
    };
    dispatch::method(&file, "write", vec![Obj::str(text)], vec![]);
    true
}

/// Forgets it.
pub(in crate::parsing) fn reset() {
    STDOUT.set(None);
    LAMBDIFIED.take();
}

/// `TmpFileManager.name`.
pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Entry(e) = o else { return None };
    (e.target == FILES.trim_end_matches('.') && matches!(name, "tmp_folder" | "cleanup"))
        .then(|| dispatch::object(&format!("{FILES}{name}"), false))
}

/// `pathlib.Path(path)`.
struct FilePath(String);

impl PyObject for FilePath {
    fn class(&self) -> &'static str {
        "pathlib.PosixPath"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        self.0.clone()
    }

    fn eq(&self, other: &Obj) -> bool {
        matches!(other, Obj::Py(p) if p.as_any().downcast_ref::<FilePath>().is_some_and(|m| m.0 == self.0))
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        crate::ctx::need_files();
        // (all text here is UTF-8)
        if let Some(e) = args.take("encoding")
            && !matches!(&e, Obj::Str(s) if &**s == "utf-8")
            && !matches!(e, Obj::None)
        {
            not_ported("a file with another encoding");
        }
        match name {
            "read_text" => {
                args.bind([], 0);
                Obj::str(&done(std::fs::read_to_string(&self.0)))
            }
            "write_text" => {
                let [data] = args.bind(["data"], 1);
                let data = text(data);
                done(std::fs::write(&self.0, &data));
                Obj::Int((data.chars().count() as i64).into())
            }
            _ => not_ported(format!("Path.{name}")),
        }
    }
}

fn text(o: Option<Obj>) -> String {
    match o {
        Some(Obj::Str(s)) => s.to_string(),
        Some(o) => type_error(format!(
            "expected str, bytes or os.PathLike object, not {}",
            type_name(&o)
        )),
        None => String::new(),
    }
}

/// `os.path.join(path, *paths)`.
fn join(parts: &[String]) -> String {
    let mut out = String::new();
    for (i, part) in parts.iter().enumerate() {
        if i == 0 || part.starts_with('/') {
            out.clone_from(part);
            continue;
        }
        if !out.is_empty() && !out.ends_with('/') {
            out.push('/');
        }
        out.push_str(part);
    }
    out
}

/// `os.path.split(path)`.
fn split(path: &str) -> (&str, &str) {
    let (head, tail) = path.split_at(path.rfind('/').map_or(0, |i| i + 1));
    match head.trim_end_matches('/') {
        "" => (head, tail),
        short => (short, tail),
    }
}

/// `os.path.abspath(path)`.
fn abspath(path: &str) -> String {
    let mut out = PathBuf::new();
    for part in cwd().join(path).components() {
        match part {
            Component::CurDir => {}
            // (the root is its own parent)
            Component::ParentDir => {
                out.pop();
            }
            part => out.push(part),
        }
    }
    shown(&out)
}

fn shown(path: &Path) -> String {
    match path.to_str() {
        Some(s) => s.to_string(),
        None => not_ported("a path that is no text"),
    }
}

/// What went wrong with a file: no part of rsympy catches one.
fn no_such_file(path: &str) -> ! {
    raise(
        ErrorKind::FileNotFoundError,
        format!("[Errno 2] No such file or directory: '{path}'"),
    )
}

/// The functions that need packages which are not installed (`libclang`,
/// `lfortran`, `matchpy`).
fn without_package(target: &str) {
    match target {
        "sympy.parsing.c.c_parser.parse_c" => {
            raise(ErrorKind::ImportError, "Module not Installed");
        }
        "sympy.parsing.fortran.fortran_parser.call_visitor" => {
            raise(ErrorKind::ImportError, "lfortran not available");
        }
        "sympy.parsing.fortran.fortran_parser.src_to_sympy" => {
            raise(ErrorKind::NameError, "name 'src_to_ast' is not defined");
        }
        "sympy.utilities.matchpy_connector.Replacer" => raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'ManyToOneMatcher'",
        ),
        _ => {}
    }
}

fn done<T>(result: std::io::Result<T>) -> T {
    result.unwrap_or_else(|e| match e.kind() {
        std::io::ErrorKind::NotFound => raise(
            ErrorKind::FileNotFoundError,
            "[Errno 2] No such file or directory",
        ),
        _ => not_ported(format!("OSError: {e}")),
    })
}

fn cwd() -> PathBuf {
    done(std::env::current_dir())
}

thread_local! {
    /// The directories and files that `tempfile` made: only these are ever
    /// deleted.
    static MADE: RefCell<Vec<PathBuf>> = const { RefCell::new(vec![]) };
    /// `TmpFileManager.tmp_folders`.
    static FOLDERS: RefCell<Vec<String>> = const { RefCell::new(vec![]) };
}

/// `tempfile.mkdtemp(suffix, prefix, dir)`, or a new file there.
fn mkdtemp(suffix: &str, prefix: &str, dir: Option<String>, file: bool) -> String {
    let process = std::process::id();
    let dir = dir.map_or_else(std::env::temp_dir, PathBuf::from);
    let mut n = MADE.with_borrow(Vec::len);
    let path = loop {
        let path = dir.join(format!("{prefix}{process}_{n}{suffix}"));
        let made = if file {
            std::fs::File::create_new(&path).map(drop)
        } else {
            std::fs::create_dir(&path)
        };
        match made {
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => n += 1,
            made => {
                done(made);
                break path;
            }
        }
    };
    MADE.with_borrow_mut(|made| made.push(path.clone()));
    shown(&path)
}

/// `shutil.rmtree(path)`.
fn rmtree(path: &str) {
    let full = PathBuf::from(abspath(path));
    let made = MADE.with_borrow(|made| made.contains(&full));
    if !made {
        not_ported("shutil.rmtree of a directory that mkdtemp did not make");
    }
    done(std::fs::remove_dir_all(&full));
}

fn path_function(name: &str, args: &mut Args) -> Option<Obj> {
    if name == "join" {
        let parts = std::mem::take(&mut args.pos);
        let parts: Vec<String> = parts.into_iter().map(|p| text(Some(p))).collect();
        return Some(Obj::str(&join(&parts)));
    }
    if !matches!(
        name,
        "abspath"
            | "basename"
            | "dirname"
            | "exists"
            | "isdir"
            | "isfile"
            | "realpath"
            | "split"
            | "splitext"
    ) {
        return None;
    }
    let [path] = args.bind(["path"], 1);
    let path = text(path);
    let file = Path::new(&path);
    Some(match name {
        "abspath" => Obj::str(&abspath(&path)),
        "realpath" => {
            let path = abspath(&path);
            match Path::new(&path).canonicalize() {
                Ok(real) => Obj::str(&real.to_string_lossy()),
                // (a path that is not there may still have links in it)
                Err(_) => not_ported("os.path.realpath of what is not there"),
            }
        }
        "basename" => Obj::str(split(&path).1),
        "splitext" => {
            let name = split(&path).1;
            // (a dot that the name begins with is part of it)
            let body = name.trim_start_matches('.');
            let at = body
                .rfind('.')
                .map_or(path.len(), |i| path.len() - body.len() + i);
            Obj::tuple(vec![Obj::str(&path[..at]), Obj::str(&path[at..])])
        }
        "dirname" => Obj::str(split(&path).0),
        "exists" => Obj::Bool(file.exists()),
        "isdir" => Obj::Bool(file.is_dir()),
        "isfile" => Obj::Bool(file.is_file()),
        _ => Obj::tuple(vec![Obj::str(split(&path).0), Obj::str(split(&path).1)]),
    })
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let files = ["os.", "_io.open", "pathlib.", "shutil.", "tempfile.", FILES];
    if files.iter().any(|f| target.starts_with(f)) {
        crate::ctx::need_files();
    }
    if let Some(name) = target.strip_prefix("os.path.") {
        return path_function(name, &mut args).ok_or(args);
    }
    without_package(target);
    Ok(match target {
        "sympy.utilities.pkgdata.get_resource" => {
            let [identifier, package] = args.bind(["identifier", "pkgname"], 1);
            crate::ctx::warn_deprecated();
            let name = text(identifier);
            // (what is beside `pkgdata.py`)
            if package.is_some() || name.contains(['/', '.']) || name.is_empty() {
                not_ported("a file among SymPy's own");
            }
            no_such_file(&name)
        }
        "sympy.matrices.matrixbase.MatrixBase" => match args.pos.is_empty() && args.kw.is_empty() {
            true => not_ported("a MatrixBase"),
            false => type_error("MatrixBase() takes no arguments"),
        },
        // (how many objects it found is Python's own matter)
        "time.time" => {
            args.bind([], 0);
            let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
            Obj::Float(now.map_or(0., |d| d.as_secs_f64()))
        }
        // (only the difference of two of them means something)
        "time.perf_counter" | "time.monotonic" => {
            static START: std::sync::LazyLock<std::time::Instant> =
                std::sync::LazyLock::new(std::time::Instant::now);
            args.bind([], 0);
            Obj::Float(START.elapsed().as_secs_f64())
        }
        "gc.collect" => crate::parsing::members::unknown("gc.collect()"),
        // (there is no pytest here to run them)
        "sympy.test" | "sympy.testing.runtests_pytest.test"
            if !args.kw.iter().any(|(k, v)| match &**k {
                "use_sympy_runner" | "parallel" | "store_durations" => true,
                "tb" => !matches!(v, Obj::Str(s)
                    if ["auto", "long", "short", "line", "native", "no"].contains(&&**s)),
                _ => false,
            }) =>
        {
            raise(
                ErrorKind::OfPython("NoPytestError"),
                "pytest must be installed to run tests via this function",
            )
        }
        "sympy.testing.runtests.run_all_tests"
            if args.pos.is_empty()
                && (args.kw.iter())
                    .any(|(k, v)| k == "test_kwargs" && matches!(v, Obj::Set(_))) =>
        {
            type_error("sympy.testing.runtests.test() argument after ** must be a mapping, not set")
        }
        "inspect.getsourcefile" => match args.pos.as_slice() {
            [Obj::Lambda(f)] => {
                let number = LAMBDIFIED.with_borrow(|(_, alive)| {
                    let found = (alive.iter()).find(|(_, g)| g.as_ptr() == Rc::as_ptr(f));
                    found.map(|(n, _)| *n)
                });
                match number {
                    Some(n) => Obj::str(&lambdified_name(n)),
                    None => return Err(args),
                }
            }
            [o @ (Obj::Int(_) | Obj::Str(_) | Obj::List(_) | Obj::Expr(_) | Obj::None)] => {
                type_error(format!(
                    "module, class, method, function, traceback, frame, or code object was \
                     expected, got {}",
                    type_name(o)
                ))
            }
            _ => return Err(args),
        },
        "pathlib.Path" | "pathlib._local.Path" => {
            let [path] = args.bind(["path"], 1);
            let path = text(path);
            if path.is_empty() || path.contains("//") || path.split('/').any(|p| p == ".") {
                not_ported("a Path that is written in another way");
            }
            Obj::Py(Rc::new(FilePath(path)))
        }
        "_io.open" => {
            let [path, mode, _buffering, encoding] =
                args.bind(["file", "mode", "buffering", "encoding"], 1);
            let mode = mode.map_or("r".to_string(), |m| text(Some(m)));
            let encoding = encoding.map_or("utf-8".to_string(), |e| match e {
                Obj::None => "utf-8".to_string(),
                e => text(Some(e)).to_lowercase(),
            });
            if !matches!(mode.as_str(), "r" | "rt")
                || !matches!(encoding.as_str(), "utf-8" | "utf8")
            {
                not_ported("open() of a file in this way");
            }
            let path = text(path);
            if !Path::new(&path).is_file() {
                match Path::new(&path).exists() {
                    true => not_ported("open() of what is no file"),
                    false => no_such_file(&path),
                }
            }
            StringIO::file(&done(std::fs::read_to_string(path)))
        }
        "os.getcwd" => {
            args.bind([], 0);
            Obj::str(&shown(&cwd()))
        }
        "os.chdir" => {
            let [path] = args.bind(["path"], 1);
            done(std::env::set_current_dir(text(path)));
            Obj::None
        }
        "os.access" => {
            let [path, mode] = args.bind(["path", "mode"], 2);
            match mode {
                Some(Obj::Int(n)) if n.is_zero() => Obj::Bool(Path::new(&text(path)).exists()),
                _ => not_ported("os.access with another mode than F_OK"),
            }
        }
        "os.listdir" => {
            let [path] = args.bind(["path"], 0);
            let path = path.map_or(".".to_string(), |p| text(Some(p)));
            let names = done(std::fs::read_dir(path))
                .map(|entry| Obj::str(&shown(Path::new(&done(entry).file_name()))));
            Obj::list(names.collect())
        }
        "tempfile.mkdtemp" | "tempfile._new_file" => {
            let given = args.bind(["suffix", "prefix", "dir"], 0);
            let [suffix, prefix, dir] = given.map(|o| o.filter(|o| !matches!(o, Obj::None)));
            let suffix = suffix.map_or(String::new(), |s| text(Some(s)));
            let prefix = prefix.map_or("tmp".to_string(), |p| text(Some(p)));
            let file = target == "tempfile._new_file";
            Obj::str(&mkdtemp(&suffix, &prefix, dir.map(|d| text(Some(d))), file))
        }
        "tempfile._append" => {
            use std::io::Write;
            let [path, data] = args.bind(["path", "data"], 2);
            let Some(Obj::Bytes(data)) = data else {
                unreachable!("standard.py gives bytes")
            };
            let full = PathBuf::from(abspath(&text(path)));
            let mut file = done(std::fs::OpenOptions::new().append(true).open(full));
            done(file.write_all(&data));
            Obj::None
        }
        "os.remove" | "os.unlink" => {
            let [path] = args.bind(["path"], 1);
            let full = PathBuf::from(abspath(&text(path)));
            if !MADE.with_borrow(|made| made.contains(&full)) {
                not_ported("os.remove of a file that tempfile did not make");
            }
            done(std::fs::remove_file(&full));
            Obj::None
        }
        "shutil.rmtree" => {
            let [path] = args.bind(["path"], 1);
            rmtree(&text(path));
            Obj::None
        }
        _ => match target.strip_prefix(FILES) {
            Some("tmp_folder") => {
                let [name] = args.bind(["name"], 0);
                let name = text(name);
                FOLDERS.with_borrow_mut(|f| {
                    if !f.contains(&name) {
                        f.push(name.clone());
                    }
                });
                Obj::str(&name)
            }
            Some("cleanup") => {
                args.bind([], 0);
                for folder in FOLDERS.take() {
                    rmtree(&folder);
                }
                Obj::None
            }
            _ => return Err(args),
        },
    })
}

/// An I/O operation on a closed file.
pub(in crate::parsing) fn closed() -> ! {
    raise(ErrorKind::ValueError, "I/O operation on closed file")
}
