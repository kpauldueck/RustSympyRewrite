"""Vectors for the ANTLR runtime (parsing/frontends/antlr): the whole tree of
SymPy's LaTeX and Autolev parsers and the errors they report, for right and
wrong input. Writes oracle/diff/core_antlr.json.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_antlr.py

Needs the antlr4 runtime (see antlr_runtime.py).
"""

import pathlib

import antlr_runtime  # noqa: F401
import antlr4
import sympy
from antlr4.dfa.DFA import DFA
from antlr4.error.ErrorListener import ErrorListener
from antlr4.tree.Tree import ErrorNode, TerminalNode
from exprenc import vector, write
from latex_strings import STRINGS, damaged
from sympy.parsing.autolev._antlr.autolevlexer import AutolevLexer
from sympy.parsing.autolev._antlr.autolevparser import AutolevParser
from sympy.parsing.latex._antlr.latexlexer import LaTeXLexer
from sympy.parsing.latex._antlr.latexparser import LaTeXParser

GRAMMARS = {"latex": (LaTeXLexer, LaTeXParser), "autolev": (AutolevLexer, AutolevParser)}


class Listener(ErrorListener):
    def __init__(self):
        self.errors = []

    def syntaxError(self, recognizer, symbol, line, column, msg, e):
        self.errors.append(f"{line}:{column} {msg}")


def forget():
    """The parser classes as in a fresh process: they keep their automata,
    which error recovery changes."""
    for classes in GRAMMARS.values():
        for cls in classes:
            for s in cls.atn.states:
                s.nextTokenWithinRule = None
            cls.decisionsToDFA[:] = [DFA(ds, i) for i, ds in enumerate(cls.atn.decisionToState)]


def token(t):
    return "-" if t is None else f"{t.type}@{t.tokenIndex}"


def show(node):
    """Everything a listener can ask of a tree."""
    if isinstance(node, TerminalNode):
        t = node.symbol
        mark = "!" if isinstance(node, ErrorNode) else ""
        return f"{mark}{t.type}@{t.tokenIndex}:{t.line}:{t.column}:{t.start}:{t.stop}:{t.text!r}"
    name = type(node).__name__.removesuffix("Context")
    head = [name, token(node.start), token(node.stop)]
    return "(" + " ".join(head + [show(c) for c in node.getChildren()]) + ")"


def tree(lang, rule, text):
    forget()
    make_lexer, make_parser = GRAMMARS[lang]
    listener = Listener()
    lexer = make_lexer(antlr4.InputStream(text))
    lexer.removeErrorListeners()
    lexer.addErrorListener(listener)
    parser = make_parser(antlr4.CommonTokenStream(lexer))
    parser.removeErrorListeners()
    parser.addErrorListener(listener)
    ctx = getattr(parser, rule)()
    return [ctx.toStringTree(recog=parser), show(ctx), listener.errors]


AUTOLEV_PIECES = list("xyqu012+-*/=:;,.<>()[]{}'^\n &") + [
    "INERTIA ", "MASS ", "FRAMES A", "CONSTANTS ", "MOTIONVARIABLES' ", ":=", "1>>", "0>", "%",
    "INPUT ", "OUTPUT ", "UNITS ", "SAVE ", "CODE ", "ALG", "PI", "1.5E3", "3.0", "=\n", "@", "$"]


def main():
    out = []
    files = sorted((pathlib.Path(sympy.__file__).parent / "parsing" / "autolev"
                    / "test-examples").rglob("*.al"))
    texts = [f.read_text() for f in files]
    lines = list(dict.fromkeys(line + "\n" for t in texts for line in t.splitlines() if line))
    cases = [("autolev", "prog", t) for t in texts + lines[::3] + ["", "\n", "x", "x=1\n"]]
    cases += [("autolev", "prog", t) for t in damaged(lines, 250, 1, AUTOLEV_PIECES)]
    cases += [("autolev", "prog", t) for t in damaged(texts, 40, 2, AUTOLEV_PIECES)
              if len(t) < 900]
    cases += [("latex", "math", s) for s in STRINGS]
    cases += [("latex", "math", s) for s in damaged(STRINGS, 300, 3)]
    for rule in ["relation", "expr", "atom", "frac", "func", "mp_nofunc"]:
        cases += [("latex", rule, s) for s in damaged(STRINGS, 10, rule)]
    for case in cases:
        out.append(vector("tree", case, tree))
    write("antlr", out, "trees and errors of SymPy's ANTLR parsers")


if __name__ == "__main__":
    main()
