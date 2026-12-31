"""The grammar of SymPy's Lark LaTeX parser, as Lark compiles it.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_tables_lark.py

Writes crates/rsympy-core/src/parsing/frontends/lark/generated_lark.rs:

- the rules, terminals and ignored terminals of `sympy.parsing.latex.lark`,
  taken from the live `lark.Lark` object, so that everything Lark does to a
  grammar (sorting alternatives, splitting optional parts, naming anonymous
  terminals) is Lark's own work;
- the regular expressions of `sympy.parsing.latex.check_matrix_delimiters`.

Regular expressions are written as the tree that Python's own `re` compiler
parses them into. The Rust parser leaves out what this grammar cannot reach
(empty rules, cycles, priorities, ...); `check` fails if that changes.
"""

import itertools
import json
import pathlib
import subprocess
from re import _constants as C
from re import _parser

from sympy.parsing import latex
from sympy.parsing.latex.lark import latex_parser
from sympy.parsing.latex.lark.transformer import TransformToSymPyExpr

OUT = (pathlib.Path(__file__).resolve().parent.parent
       / "crates/rsympy-core/src/parsing/frontends/lark/generated_lark.rs")


def char(code):
    if 32 <= code < 127 and chr(code) not in "'\\":
        return repr(chr(code))
    return f"'\\u{{{code:x}}}'"


def text(s):
    return json.dumps(str(s))


def nodes(items):
    out = []
    for literal, group in itertools.groupby(items, lambda i: i[0] is C.LITERAL):
        if literal:
            out.append(f"Node::Text({text(''.join(chr(a) for _, a in group))})")
        else:
            out += map(node, group)
    return ", ".join(out)


def seq(items):
    return f"&[{nodes(items)}]"


def char_set(items):
    negated, out = False, []
    for op, arg in items:
        if op is C.NEGATE:
            negated = True
        elif op is C.LITERAL:
            out.append(f"Class::Range({char(arg)}, {char(arg)})")
        elif op is C.RANGE:
            out.append(f"Class::Range({char(arg[0])}, {char(arg[1])})")
        elif op is C.CATEGORY:
            name = {C.CATEGORY_DIGIT: "Digit", C.CATEGORY_SPACE: "Space"}[arg]
            out.append(f"Class::{name}")
        else:
            raise NotImplementedError(op)
    return f"Node::Set({str(negated).lower()}, &[{', '.join(out)}])"


def node(item):
    op, arg = item
    if op is C.NOT_LITERAL:
        return char_set([(C.NEGATE, None), (C.LITERAL, arg)])
    if op is C.ANY:
        return "Node::Any"
    if op is C.IN:
        return char_set(arg)
    if op is C.BRANCH:
        assert arg[0] is None
        return f"Node::Either(&[{', '.join(map(seq, arg[1]))}])"
    if op is C.SUBPATTERN:
        _, add, remove, body = arg
        assert not add and not remove
        return nodes(body)
    if op in (C.MAX_REPEAT, C.MIN_REPEAT):
        low, high, body = arg
        assert body.getwidth()[0] > 0
        high = "usize::MAX" if high is C.MAXREPEAT else high
        return f"Node::Repeat({low}, {high}, {str(op is C.MAX_REPEAT).lower()}, {seq(body)})"
    if op is C.ASSERT_NOT:
        direction, body = arg
        assert direction == -1 and all(o is C.LITERAL for o, _ in body)
        return f"Node::NotAfter({text(''.join(chr(a) for _, a in body))})"
    raise NotImplementedError(op)


def regex(pattern):
    tree = _parser.parse(pattern)
    assert not tree.state.flags & ~C.SRE_FLAG_UNICODE
    return seq(tree)


def check(lark):
    """What the Rust parser takes for granted."""
    options = lark.options
    assert (options.parser, options.lexer, options.ambiguity) == ("earley", "dynamic", "explicit")
    assert options.start == ["latex_string"] and options.ordered_sets
    parser = lark.parser.parser
    # no priorities: the alternatives of a node are sorted by rule order only
    assert parser.forest_sum_visitor is None
    # no empty rules, so nothing is ever completed where it started
    assert not parser.NULLABLE and all(r.expansion for r in lark.rules)
    for r in lark.rules:
        o = r.options
        assert r.alias is None and o.keep_all_tokens and not o.expand1
        assert o.template_source is None and not o.empty_indices
    # no rule derives itself alone, so the forest has no cycles
    alone = {}
    for r in lark.rules:
        if len(r.expansion) == 1 and not r.expansion[0].is_term:
            alone.setdefault(r.origin, set()).add(r.expansion[0])

    def reach(sym, path):
        assert sym not in path, path
        for s in alone.get(sym, ()):
            reach(s, (*path, sym))
    for sym in alone:
        reach(sym, ())


def check_transformer(lark):
    """The callbacks that transformer.rs has: one for every tree but these
    two, and for these tokens."""
    t = TransformToSymPyExpr
    names = {r.origin.name for r in lark.rules if not r.origin.name.startswith("_")}
    assert {n for n in names | {"_ambig"} if not hasattr(t, n)} == {
        "_ambig", "matrix_body", "matrix_row"}
    assert {x.name for x in lark.terminals if hasattr(t, x.name)} == {
        "SYMBOL", "DIGIT", "CMD_INFTY", "GREEK_SYMBOL_WITH_PRIMES",
        *(f"{a}_SYMBOL_WITH_{b}_SUBSCRIPT" for a in ("LATIN", "GREEK") for b in ("LATIN", "GREEK"))}


def main():
    lark = latex_parser._lark_latex_parser.parser
    check(lark)
    check_transformer(lark)
    parser = lark.parser.parser
    terminals = {t.name: i for i, t in enumerate(lark.terminals)}
    origins = list(dict.fromkeys(r.origin.name for r in lark.rules))
    rule_number = {r: i for i, r in enumerate(lark.rules)}

    def symbol(s):
        table = terminals if s.is_term else {n: i for i, n in enumerate(origins)}
        return f"Symbol::{'Terminal' if s.is_term else 'Rule'}({table[s.name]})"

    out = [
        "// Generated by oracle/gen_tables_lark.py. Do not edit.",
        "",
        "use super::regex::{Class, Node};",
        "use super::{Rule, Symbol, Terminal};",
        "",
        "/// The terminals of the grammar, in Lark's order.",
        "pub(super) static TERMINALS: &[Terminal] = &[",
    ]
    for t in lark.terminals:
        assert not t.pattern.flags
        out.append(f"    Terminal {{ name: {text(t.name)}, "
                   f"pattern: {regex(t.pattern.to_regexp())} }},")
    out += ["];", "", "/// What `%ignore` names, as indices into [`TERMINALS`].",
            f"pub(super) static IGNORE: &[u16] = &{[terminals[n] for n in lark.lexer_conf.ignore]};",
            "", "/// The left-hand sides of the rules.",
            f"pub(super) static ORIGINS: &[&str] = &[{', '.join(map(text, origins))}];",
            "", "/// The rules, in Lark's order.", "pub(super) static RULES: &[Rule] = &["]
    for r in lark.rules:
        out.append(f"    Rule {{ origin: {origins.index(r.origin.name)}, order: {r.order}, "
                   f"expansion: &[{', '.join(map(symbol, r.expansion))}] }},")
    out += ["];", "",
            "/// `Parser.predictions`: for each of [`ORIGINS`], the rules that can start",
            "/// where it does, in the order in which they are predicted.",
            "pub(super) static PREDICTIONS: &[&[u16]] = &["]
    by_name = {s.name: rules for s, rules in parser.predictions.items()}
    for n in origins:
        out.append(f"    &{[rule_number[r] for r in by_name[n]]},")
    out += ["];", "",
            "/// `sympy.parsing.latex.MATRIX_DELIMS`: what opens a matrix, what closes it.",
            "pub(super) static MATRIX_DELIMS: &[(&[Node], &[Node])] = &["]
    ends = list(latex.MATRIX_DELIMS.values())
    assert len(set(ends)) == len(ends) and not set(ends) & set(latex.MATRIX_DELIMS)
    for begin, end in latex.MATRIX_DELIMS.items():
        out.append(f"    ({regex(begin)}, {regex(end)}),")
    out += ["];", ""]
    text_of = pathlib.Path(latex_parser.__file__).with_name("grammar") / "latex.lark"
    out += ["/// `grammar/latex.lark`: what a grammar that changes it begins with.",
            f"pub(super) static GRAMMAR: &str = r####\"{text_of.read_text(encoding='utf-8')}\"####;", ""]
    OUT.write_text("\n".join(out))
    subprocess.run(["rustfmt", "--edition", "2024", str(OUT)], check=True)
    print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
