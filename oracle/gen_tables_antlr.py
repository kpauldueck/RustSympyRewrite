"""Generate the lexers and parsers of SymPy's two ANTLR grammars for
crates/rsympy-core/src/parsing/frontends/antlr/, from the pinned SymPy.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python .venv/bin/python oracle/gen_tables_antlr.py

Writes generated_antlr.rs: for LaTeX and Autolev, the serialized automata of
`_antlr/*lexer.py` and `*parser.py`, the names of rules and tokens, and the
body of every parser method, statement by statement (`Op`). The bodies matter:
ANTLR writes `if`, `while` or `adaptivePredict` for a decision depending on the
grammar, and they differ in what they do with wrong input.

The files are read as text (Python's `ast`), so the antlr4 runtime is not
needed. CI regenerates the file and fails if it differs from what is committed.
"""

import ast
import json
import pathlib
import textwrap

import sympy

SRC = pathlib.Path(sympy.__file__).parent / "parsing"
OUT = (pathlib.Path(__file__).resolve().parent.parent / "crates" / "rsympy-core"
       / "src" / "parsing" / "frontends" / "antlr" / "generated_antlr.rs")


def src(node):
    return ast.unparse(node)


def serialized(tree):
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef)
              and n.name == "serializedATN")
    return ast.literal_eval(fn.body[0].value)


def the_class(tree, name):
    return next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == name)


def constants(cls):
    out = {}
    for n in cls.body:
        if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name):
            try:
                out[n.targets[0].id] = ast.literal_eval(n.value)
            except ValueError:
                pass
    return out


class Rules:
    """The methods of a generated parser as `Op`s."""

    def __init__(self, cls):
        self.cls = cls
        self.const = constants(cls)
        self.names = self.const["ruleNames"]
        self.max_token = len(self.const["symbolicNames"]) - 1

    def token(self, node):
        assert isinstance(node, ast.Attribute), src(node)
        return self.const[node.attr]

    def label(self, call):
        name = call.func.attr
        assert name.endswith("Context")
        return json.dumps(name[:-len("Context")])

    def tokens_of(self, cond):
        """The tokens `_la` for which a condition holds."""
        code = compile(ast.Expression(cond), "cond", "eval")
        return self.tokens([t for t in range(-1, self.max_token + 1)
                            if eval(code, {"_la": t})])

    @staticmethod
    def tokens(ts):
        return "&[" + ", ".join(map(str, ts)) + "]"

    def call(self, node):
        """`self.match(T)` or `self.<rule>(prec)`."""
        name = node.func.attr
        if name == "match":
            return f"Op::Match({self.token(node.args[0])})"
        prec = ast.literal_eval(node.args[0]) if node.args else 0
        return f"Op::Call({self.names.index(name)}, {prec})"

    def block(self, stmts):
        return "&[" + ", ".join(self.stmts(stmts)) + "]"

    @staticmethod
    def predict(stmt, var):
        """`var = self._interp.adaptivePredict(self._input, D, self._ctx)`: D."""
        if (isinstance(stmt, ast.Assign) and src(stmt.targets[0]) == var
                and isinstance(stmt.value, ast.Call)
                and src(stmt.value.func) == "self._interp.adaptivePredict"):
            return ast.literal_eval(stmt.value.args[1])
        return None

    def chain(self, node, test):
        """An if/elif chain: [(test(cond), body)], else body."""
        rows = []
        while True:
            rows.append((test(node.test), self.block(node.body)))
            if len(node.orelse) == 1 and isinstance(node.orelse[0], ast.If):
                node = node.orelse[0]
            else:
                return rows, node.orelse

    @staticmethod
    def no_viable(stmts):
        if not stmts or [src(s) for s in stmts] == ["pass"]:
            return False
        assert [src(s) for s in stmts] == ["raise NoViableAltException(self)"]
        return True

    @staticmethod
    def equals(var):
        def f(cond):
            assert isinstance(cond, ast.Compare) and src(cond.left) == var, src(cond)
            return ast.literal_eval(cond.comparators[0])
        return f

    def token_in(self, cond):
        assert isinstance(cond, ast.Compare) and src(cond.left) == "token"
        return self.tokens(ast.literal_eval(cond.comparators[0]))

    def stmts(self, stmts):
        out = []
        i = 0
        while i < len(stmts):
            s = stmts[i]
            text = src(s)
            following = stmts[i + 1] if i + 1 < len(stmts) else None
            i += 1
            if isinstance(s, ast.Pass) or text in ("self._la = 0", "_prevctx = localctx"):
                continue
            if text.startswith("self.state = "):
                out.append(f"Op::State({ast.literal_eval(s.value)})")
            elif text == "self._errHandler.sync(self)":
                out.append("Op::Sync")
            elif text == "self._ctx = localctx":
                out.append("Op::SetCtx")
            elif text == "self._ctx.stop = self._input.LT(-1)":
                out.append("Op::Stop")
            elif text.startswith("self.enterOuterAlt(localctx, "):
                out.append("Op::OuterAlt")
            elif text == "token = self._input.LA(1)":
                rows, other = self.chain(following, self.token_in)
                strict = "true" if self.no_viable(other) else "false"
                i += 1
                out.append("Op::Switch(&[" + ", ".join(f"({t}, {b})" for t, b in rows)
                           + f"], {strict})")
            elif text == "_la = self._input.LA(1)":
                if following is None:
                    # the end of a `while` body, whose condition reads it again
                    out.append(None)
                    continue
                if isinstance(following, ast.While) and src(following.test) == "True":
                    continue  # read again before it is used
                i += 1
                if isinstance(following, ast.While):
                    body = self.stmts(following.body)
                    assert body.pop() is None and None not in body
                    assert not following.orelse
                    out.append(f"Op::While({self.tokens_of(following.test)}, "
                               f"&[{', '.join(body)}])")
                elif [src(x) for x in following.body] == ["self._errHandler.recoverInline(self)"]:
                    assert isinstance(following.test, ast.UnaryOp)
                    assert [src(x) for x in following.orelse] == [
                        "self._errHandler.reportMatch(self)", "self.consume()"]
                    out.append(f"Op::MatchSet({self.tokens_of(following.test.operand)})")
                elif isinstance(following.body[0], ast.Break):
                    # the end of a `while True`
                    assert isinstance(following.test, ast.UnaryOp) and i == len(stmts)
                    out.append(("while", self.tokens_of(following.test.operand)))
                else:
                    assert isinstance(following, ast.If) and not following.orelse, src(following)
                    out.append(f"Op::If({self.tokens_of(following.test)}, "
                               f"{self.block(following.body)})")
            elif isinstance(s, ast.While) and src(s.test) == "True":
                body = self.stmts(s.body)
                word, tokens = body.pop()
                assert word == "while"
                out.append(f"Op::DoWhile({tokens}, &[{', '.join(body)}])")
            elif self.predict(s, "la_") is not None:
                rows, other = self.chain(following, self.equals("la_"))
                assert not other
                i += 1
                out.append(f"Op::Predict({self.predict(s, 'la_')}, &["
                           + ", ".join(f"({a}, {b})" for a, b in rows) + "])")
            elif text == "_alt = 1" or self.predict(s, "_alt") is not None:
                if following is None:
                    out.append(None)
                    continue
                assert isinstance(following, ast.While)
                i += 1
                test = following.test.values
                assert src(test[1]) == "_alt != ATN.INVALID_ALT_NUMBER" and len(test) == 2
                leave = ast.literal_eval(test[0].comparators[0])
                head = following.body[0]
                assert isinstance(head, ast.If) and self.equals("_alt")(head.test) == 1
                again = self.predict(following.body[-1], "_alt")
                first = self.predict(s, "_alt")
                assert first in (None, again) and again is not None
                strict = self.no_viable(head.orelse)
                assert strict == (first is None)
                tail = self.stmts(following.body[1:-1])
                out.append("Op::Loop { decision: %d, leave: %d, at_least_once: %s, body: %s, tail: &[%s] }"
                           % (again, leave, "true" if first is None else "false",
                              self.block(head.body), ", ".join(tail)))
            elif isinstance(s, ast.If) and src(s.test) == "self._parseListeners is not None":
                continue
            elif isinstance(s, ast.If) and src(s.test).startswith("not self.precpred("):
                prec = ast.literal_eval(s.test.operand.args[1])
                assert src(s.body[1]).startswith("raise FailedPredicateException(self, ")
                assert ast.literal_eval(s.body[1].exc.args[1]) == f"self.precpred(self._ctx, {prec})"
                out.append(f"Op::PrecPred({prec})")
            elif isinstance(s, ast.Expr) and isinstance(s.value, ast.Call):
                out.append(self.call(s.value))
            elif text.startswith("localctx = "):
                call = s.value
                if len(call.args) == 2 and src(call.args[1]) == "localctx":
                    out.append(f"Op::Relabel({self.label(call)})")
                else:
                    if len(call.args) == 3:
                        assert [src(a) for a in call.args[1:]] == ["_parentctx", "_parentState"]
                    else:
                        inner = call.args[1]
                        assert [src(a) for a in inner.args[1:]] == ["_parentctx", "_parentState"]
                    assert src(following).startswith("self.pushNewRecursionContext(localctx, _startState, ")
                    i += 1
                    out.append(f"Op::Push({self.label(call)})")
            elif text.startswith("localctx.") and isinstance(s.value, ast.Call):
                out.append(f"Op::Field({json.dumps(s.targets[0].attr)}, &{self.call(s.value)})")
            else:
                raise AssertionError(text)
        return out

    def rule(self, index, name):
        fn = next(n for n in self.cls.body if isinstance(n, ast.FunctionDef) and n.name == name)
        *head, attempt, last = fn.body
        assert src(last) == "return localctx"
        assert isinstance(attempt, ast.Try)
        assert [src(s) for s in attempt.handlers[0].body] == [
            "localctx.exception = re", "self._errHandler.reportError(self, re)",
            "self._errHandler.recover(self, re)"]
        end = [src(s) for s in attempt.finalbody]
        head = [s for s in head if src(s) != "self._la = 0"]
        enter = head[-1].value
        start = ast.literal_eval(enter.args[1])
        assert src(enter.args[2]) == f"self.RULE_{name}"
        assert self.const[f"RULE_{name}"] == index
        recursive = enter.func.attr == "enterRecursionRule"
        if recursive:
            assert end == ["self.unrollRecursionContexts(_parentctx)"]
            assert [src(s) for s in head[:2]] == ["_parentctx = self._ctx", "_parentState = self.state"]
            assert src(head[4]) == f"_startState = {start}"
            create = head[2]
        else:
            assert end == ["self.exitRule()"] and enter.func.attr == "enterRule"
            assert len(head) == 2
            create = head[0]
        assert src(create.value.args[1]) == "self._ctx"
        return ("Rule { name: %s, label: %s, start: %d, recursive: %s, body: %s }"
                % (json.dumps(name), self.label(create.value), start,
                   "true" if recursive else "false", self.block(attempt.body)))


def ints(name, xs):
    rows = textwrap.fill(", ".join(map(str, xs)), 96, initial_indent="    ",
                         subsequent_indent="    ")
    return f"#[rustfmt::skip]\nstatic {name}: &[i32] = &[\n{rows},\n];\n"


def strs(name, xs):
    return (f"#[rustfmt::skip]\nstatic {name}: &[&str] = &[\n"
            + "".join(f"    {json.dumps(x)},\n" for x in xs) + "];\n")


def main():
    out = ["""\
// Generated by oracle/gen_tables_antlr.py from SymPy 1.14's LaTeX and Autolev
// parsers (generated by ANTLR 4.11). Do not edit.

use super::grammar::{Grammar, Op, Rule};
"""]
    for up, cls, package, low in [("LATEX", "LaTeX", "latex", "latex"),
                                  ("AUTOLEV", "Autolev", "autolev", "autolev")]:
        lexer = ast.parse((SRC / package / "_antlr" / f"{low}lexer.py").read_text())
        parser = ast.parse((SRC / package / "_antlr" / f"{low}parser.py").read_text())
        rules = Rules(the_class(parser, f"{cls}Parser"))
        out.append(ints(f"{up}_LEXER", serialized(lexer)))
        out.append(ints(f"{up}_PARSER", serialized(parser)))
        out.append(strs(f"{up}_LITERAL", rules.const["literalNames"]))
        out.append(strs(f"{up}_SYMBOLIC", rules.const["symbolicNames"]))
        rows = "".join(f"    {rules.rule(i, n)},\n" for i, n in enumerate(rules.names))
        out.append(f"#[rustfmt::skip]\nstatic {up}_RULES: &[Rule] = &[\n{rows}];\n")
        out.append(f"""\
pub(super) static {up}: Grammar = Grammar {{
    lexer: {up}_LEXER,
    parser: {up}_PARSER,
    literal: {up}_LITERAL,
    symbolic: {up}_SYMBOLIC,
    rules: {up}_RULES,
}};
""")
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text("\n".join(out))
    print("wrote", OUT)


if __name__ == "__main__":
    main()
