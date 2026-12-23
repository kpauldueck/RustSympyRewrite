"""Translate the C actions of python.gram into Rust expressions of type `Val`.

The actions are C expressions over a small vocabulary (AST constructors,
`_PyPegen_*` helpers, the RAISE_* macros, field accesses). This parses
them into a tree and prints Rust.
"""
import re

TOKEN_RE = re.compile(r"""
    (?P<ws>\s+)
  | (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<num>\d+)
  | (?P<id>[A-Za-z_][A-Za-z_0-9]*)
  | (?P<op>->|==|!=|&&|\|\||[-+*/()?:,.\[\]!<>])
""", re.X)


def lex(s):
    out = []
    pos = 0
    while pos < len(s):
        m = TOKEN_RE.match(s, pos)
        if not m:
            raise SyntaxError(f"cannot lex {s[pos:]!r} in {s!r}")
        pos = m.end()
        kind = m.lastgroup
        if kind == "ws":
            continue
        out.append((kind, m.group()))
    out.append(("end", ""))
    return out


TYPE_NAMES = re.compile(r"^(asdl_\w+|\w+_ty|void|Token|AugOperator|KeyValuePair|"
                        r"CmpopExprPair|NameDefaultPair|SlashWithDefault|StarEtc|"
                        r"KeywordOrStarred|ResultTokenWithMetadata|KeyPatternPair)$")


class P:
    def __init__(self, s):
        self.toks = lex(s)
        self.i = 0
        self.src = s

    def peek(self, k=0):
        return self.toks[self.i + k]

    def next(self):
        t = self.toks[self.i]
        self.i += 1
        return t

    def expect(self, v):
        t = self.next()
        if t[1] != v:
            raise SyntaxError(f"expected {v!r}, got {t!r} in {self.src!r}")
        return t

    def parse(self):
        e = self.expr()
        if self.peek()[0] != "end":
            raise SyntaxError(f"trailing {self.peek()} in {self.src!r}")
        return e

    def expr(self):
        c = self.oror()
        if self.peek()[1] == "?":
            self.next()
            a = self.expr()
            self.expect(":")
            b = self.expr()
            return ("?:", c, a, b)
        return c

    def oror(self):
        a = self.eq()
        while self.peek()[1] in ("||", "&&"):
            op = self.next()[1]
            b = self.eq()
            a = (op, a, b)
        return a

    def eq(self):
        a = self.add()
        while self.peek()[1] in ("==", "!="):
            op = self.next()[1]
            b = self.add()
            a = (op, a, b)
        return a

    def add(self):
        a = self.unary()
        while self.peek()[1] in ("+", "-"):
            op = self.next()[1]
            b = self.unary()
            a = (op, a, b)
        return a

    def is_cast(self):
        # '(' TYPE ['*'] ')'
        if self.peek()[1] != "(":
            return False
        t = self.peek(1)
        if t[0] != "id" or not TYPE_NAMES.match(t[1]):
            return False
        k = 2
        while self.peek(k)[1] == "*":
            k += 1
        return self.peek(k)[1] == ")"

    def unary(self):
        if self.peek()[1] == "!":
            self.next()
            return ("!", self.unary())
        if self.peek()[1] == "-":
            self.next()
            return ("neg", self.unary())
        if self.is_cast():
            self.next()
            ty = self.next()[1]
            while self.peek()[1] == "*":
                self.next()
            self.expect(")")
            return ("cast", ty, self.unary())
        return self.postfix()

    def postfix(self):
        e = self.primary()
        while True:
            t = self.peek()[1]
            if t == "(":
                self.next()
                args = []
                if self.peek()[1] != ")":
                    while True:
                        args.append(self.arg())
                        if self.peek()[1] == ",":
                            self.next()
                            continue
                        break
                self.expect(")")
                e = ("call", e, args)
            elif t == "->":
                self.next()
                e = ("->", e, self.next()[1])
            elif t == ".":
                self.next()
                e = (".", e, self.next()[1])
            elif t == "[":
                self.next()
                i = self.expr()
                self.expect("]")
                e = ("[]", e, i)
            else:
                return e

    def arg(self):
        # a type as an argument (CHECK(type, x))
        t = self.peek()
        if t[0] == "id" and TYPE_NAMES.match(t[1]):
            k = 1
            while self.peek(k)[1] == "*":
                k += 1
            if self.peek(k)[1] in (",", ")"):
                self.i += k
                return ("type", t[1])
        return self.expr()

    def primary(self):
        t = self.next()
        if t[0] == "id":
            return ("id", t[1])
        if t[0] == "num":
            return ("num", int(t[1]))
        if t[0] == "str":
            s = t[1]
            while self.peek()[0] == "str":
                s = s[:-1] + self.next()[1][1:]
            return ("str", s)
        if t[1] == "(":
            e = self.expr()
            self.expect(")")
            return e
        raise SyntaxError(f"unexpected {t!r} in {self.src!r}")


def parse_c(s):
    return P(s).parse()


# --------------------------------------------------------------------------
# Rust emission

AST_CONSTANTS = {
    # operator, unaryop, boolop, cmpop, expr_context
    "Add", "Sub", "Mult", "MatMult", "Div", "Mod", "Pow", "LShift", "RShift",
    "BitOr", "BitXor", "BitAnd", "FloorDiv", "Invert", "Not", "UAdd", "USub",
    "And", "Or", "Eq", "NotEq", "Lt", "LtE", "Gt", "GtE", "Is", "IsNot", "In",
    "NotIn", "Load", "Store", "Del",
}

PY_CONSTANTS = {
    "Py_None": "Const::None", "Py_True": "Const::True", "Py_False": "Const::False",
    "Py_Ellipsis": "Const::Ellipsis",
}

TARGETS = {"STAR_TARGETS": "Targets::Star", "DEL_TARGETS": "Targets::Del",
           "FOR_TARGETS": "Targets::For"}

# Kind names that differ from the C constructor suffix.
KIND_NAMES = {
    "Expr": "ExprStmt", "comprehension": "Comprehension", "arguments": "Arguments",
    "arg": "Arg", "keyword": "Keyword", "alias": "Alias", "withitem": "Withitem",
    "match_case": "MatchCase",
}

# Helpers that return a C int used as a condition.
BOOL_HELPERS = {"_PyPegen_check_legacy_stmt", "_PyPegen_tokens_are_adjacent",
                "_PyPegen_check_barry_as_flufl", "PyErr_Occurred"}

RAISE_SIMPLE = {
    "RAISE_SYNTAX_ERROR": ("SyntaxError", "false"),
    "RAISE_INDENTATION_ERROR": ("IndentationError", "false"),
    "RAISE_SYNTAX_ERROR_ON_NEXT_TOKEN": ("SyntaxError", "true"),
}
RAISE_LOC = {
    # macro: index of the message argument
    "RAISE_SYNTAX_ERROR_KNOWN_RANGE": 2,
    "RAISE_SYNTAX_ERROR_KNOWN_LOCATION": 1,
    "RAISE_SYNTAX_ERROR_STARTING_FROM": 1,
}


class Emit:
    def __init__(self, variables):
        self.vars = variables

    def val(self, e):
        """A Rust expression of type Val."""
        k = e[0]
        if k == "id":
            name = e[1]
            if name in self.vars:
                return f"{name}.clone()"
            if name == "NULL":
                return "Val::Null"
            if name in AST_CONSTANTS:
                return f"Val::Kind(Kind::{name})"
            if name in PY_CONSTANTS:
                return f"Val::Const({PY_CONSTANTS[name]})"
            raise SyntaxError(f"unknown name {name}")
        if k == "num":
            return f"Val::Int({e[1]})"
        if k == "cast":
            return self.val(e[2])
        if k == "?:":
            return f"if {self.cond(e[1])} {{ {self.val(e[2])} }} else {{ {self.val(e[3])} }}"
        if k == "->" or k == ".":
            return self.field(e)
        if k == "call":
            return self.call(e)
        raise SyntaxError(f"cannot emit {e!r} as a value")

    def field(self, e):
        # x->v.K.f, x->key, x->value, x->kind
        if e[0] == "." and e[1][0] == "." and e[1][1][0] == "->" and e[1][1][2] == "v":
            base = e[1][1][1]
            kind = e[1][2]
            f = e[2]
            return f"{self.val(base)}.field(Kind::{KIND_NAMES.get(kind, kind)}, {f!r})".replace("'", '"')
        if e[0] == "->":
            base, f = e[1], e[2]
            if f == "kind":
                return f"{self.val(base)}.aug_kind()"
            if f in ("key", "value"):
                return f"{self.val(base)}.kv_{f}()"
        raise SyntaxError(f"cannot emit field {e!r}")

    def cond(self, e):
        """A Rust expression of type bool."""
        k = e[0]
        if k == "call" and e[1][0] == "id" and e[1][1] in BOOL_HELPERS:
            f = e[1][1]
            args = e[2]
            if f == "PyErr_Occurred":
                return "self.err.is_some()"
            if f == "_PyPegen_tokens_are_adjacent":
                return f"self.tokens_are_adjacent(&{self.val(args[0])}, &{self.val(args[1])})"
            if f == "_PyPegen_check_legacy_stmt":
                return f"self.check_legacy_stmt(&{self.val(args[1])})"
            if f == "_PyPegen_check_barry_as_flufl":
                return f"self.check_barry_as_flufl(&{self.val(args[1])})"
        if k == "==" or k == "!=":
            return f"{self.intval(e[1])} {k} {self.intval(e[2])}"
        if k == "id" and e[1] in self.vars:
            return f"{e[1]}.truthy()"
        if k == "cast":
            return self.cond(e[2])
        return f"{self.val(e)}.truthy()"

    def intval(self, e):
        k = e[0]
        if k == "num":
            return str(e[1])
        if k == "call" and e[1] == ("id", "asdl_seq_LEN"):
            return f"{self.val(e[2][0])}.seq_len()"
        if k == "->" and e[2] == "level":
            # p->tokens[p->mark-1]->level
            t = e[1]
            assert t[0] == "[]" and t[1] == ("->", ("id", "p"), "tokens"), e
            idx = t[2]
            assert idx == ("-", ("->", ("id", "p"), "mark"), ("num", 1)), idx
            return "self.toks[self.mark - 1].level"
        raise SyntaxError(f"cannot emit int {e!r}")

    def msg(self, e):
        # The message only (its format arguments are left out: messages
        # need not match). A conditional message takes its first string.
        if e[0] == "?:":
            return self.msg(e[2])
        assert e[0] == "str", e
        return e[1]

    def call(self, e):
        fn = e[1]
        args = e[2]
        assert fn[0] == "id", e
        f = fn[1]
        if f.startswith("_PyAST_"):
            name = f[len("_PyAST_"):]
            kind = KIND_NAMES.get(name, name)
            vals = [a for a in args
                    if a != ("id", "EXTRA") and a != ("->", ("id", "p"), "arena")]
            fields = [self.val(a) for a in vals]
            if any("self." in a for a in fields):
                lets = " ".join(f"let _f{i} = {a};" for i, a in enumerate(fields))
                names = ", ".join(f"_f{i}" for i in range(len(fields)))
                return f"{{ {lets} self.ast(Kind::{kind}, vec![{names}]) }}"
            return f"self.ast(Kind::{kind}, vec![{', '.join(fields)}])"
        if f == "CHECK":
            return self_call("check", [self.val(args[1])])
        if f == "CHECK_NULL_ALLOWED":
            return self_call("check_null_allowed", [self.val(args[1])])
        if f == "CHECK_VERSION":
            return self_call("check_version", [str(args[1][1]), self.val(args[3])])
        if f == "NEW_TYPE_COMMENT":
            return f"self.new_type_comment({self.val(args[1])})"
        if f in RAISE_SIMPLE:
            cls, use_mark = RAISE_SIMPLE[f]
            return f"self.raise_error(ErrorKind::{cls}, {use_mark}, {self.msg(args[0])})"
        if f in RAISE_LOC:
            return (f"self.raise_error_known_location(ErrorKind::SyntaxError, "
                    f"{self.msg(args[RAISE_LOC[f]])})")
        if f == "RAISE_ERROR_KNOWN_LOCATION":
            assert args[1] == ("id", "PyExc_SyntaxError"), e
            return (f"self.raise_error_known_location(ErrorKind::SyntaxError, "
                    f"{self.msg(args[6])})")
        if f == "RAISE_SYNTAX_ERROR_INVALID_TARGET":
            return self_call("raise_invalid_target",
                             [TARGETS[args[0][1]], self.val(args[1])])
        if f == "asdl_seq_GET":
            return f"{self.val(args[0])}.seq_get({self.intval(args[1])})"
        if f in ("PyPegen_last_item", "PyPegen_first_item"):
            which = "last" if "last" in f else "first"
            return f"{self.val(args[0])}.seq_{which}()"
        if f.startswith("_PyPegen_"):
            name = f[len("_PyPegen_"):]
            rest = list(args)
            if rest and rest[0] == ("id", "p"):
                rest = rest[1:]
            rest = [a for a in rest
                    if a != ("id", "EXTRA") and a != ("->", ("id", "p"), "arena")]
            return self_call(name, [self.val(a) for a in rest])
        raise SyntaxError(f"unknown function {f}")


def self_call(method, args):
    """`self.method(args)`. Arguments that call `self` themselves are
    bound first: Rust does not nest the two mutable borrows."""
    if not any("self." in a for a in args):
        return f"self.{method}({', '.join(args)})"
    lets = " ".join(f"let _a{i} = {a};" for i, a in enumerate(args))
    names = ", ".join(f"_a{i}" for i in range(len(args)))
    return f"{{ {lets} self.{method}({names}) }}"


def translate(action, variables):
    return Emit(set(variables)).val(parse_c(action))
