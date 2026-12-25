"""Translate CPython 3.13.16's Grammar/python.gram into Rust, rule by rule,
the way Tools/peg_generator/pegen/c_generator.py translates it into C.

    python oracle/pegen_rs/gen_rs.py crates/rsympy-core/src/parsing/generated_grammar.rs

This needs CPython's source, unpacked (or linked) at oracle/cpython:
https://www.python.org/ftp/python/3.13.16/Python-3.13.16.tgz. ci.sh does
not run it, since that source is not in the repository; the grammar only
changes when the pinned Python does.

The control flow of each generated function is that of the C one (the
same alternatives in the same order, the same memoization, the same
left-recursion loop, the same error checks); the C actions are translated
by cact.py into calls of the helpers in parsing/parser.rs.
"""
import ast
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CPY = os.path.join(HERE, "..", "cpython")
sys.path.insert(0, os.path.join(CPY, "Tools", "peg_generator"))
sys.path.insert(0, HERE)

from pegen.build import build_parser, generate_token_definitions  # noqa: E402
from pegen.grammar import (  # noqa: E402
    Alt, Cut, Forced, Gather, GrammarVisitor, Group, Leaf, Lookahead, NamedItem,
    NameLeaf, NegativeLookahead, Opt, PositiveLookahead, Repeat0, Repeat1, Rhs,
    Rule, StringLeaf,
)
from pegen.parser_generator import ParserGenerator  # noqa: E402

import cact  # noqa: E402

BASE_NODETYPES = {"NAME": "name_token", "NUMBER": "number_token",
                  "STRING": "string_token", "SOFT_KEYWORD": "soft_keyword_token"}


def rust_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def fn_name(rule):
    return "r" + rule if rule.startswith("_") else "r_" + rule


class Call:
    """One item of an alternative, as Rust.

    kind: "val" (expr: Option<Val>), "opt" (expr: Option<Val>, always
    succeeds unless an error is set), "bool" (a lookahead), "cut".
    """

    def __init__(self, expr, var=None, kind="val", nodetype=None):
        self.expr = expr
        self.var = var
        self.kind = kind
        self.nodetype = nodetype

    def copy(self):
        return Call(self.expr, self.var, self.kind, self.nodetype)


class CallMaker(GrammarVisitor):
    def __init__(self, gen, exact_tokens, non_exact_tokens):
        self.gen = gen
        self.exact_tokens = exact_tokens
        self.non_exact_tokens = non_exact_tokens
        self.cache = {}

    def keyword_helper(self, keyword):
        return Call(f"self.expect_token({self.gen.keywords[keyword]})", "_keyword",
                    nodetype="KEYWORD")

    def soft_keyword_helper(self, value):
        return Call(f"self.expect_soft_keyword({value})", "_keyword",
                    nodetype="SOFT_KEYWORD")

    def visit_NameLeaf(self, node):
        name = node.value
        if name in self.non_exact_tokens:
            if name in BASE_NODETYPES:
                return Call(f"self.{BASE_NODETYPES[name]}()", f"{name.lower()}_var",
                            nodetype=name)
            return Call(f"self.expect_token(tok::{name})", f"{name.lower()}_var",
                        nodetype="GENERIC_TOKEN")
        return Call(f"self.{fn_name(name)}()", f"{name}_var")

    def visit_StringLeaf(self, node):
        val = ast.literal_eval(node.value)
        if re.match(r"[a-zA-Z_]\w*\Z", val):
            if node.value.endswith("'"):
                return self.keyword_helper(val)
            return self.soft_keyword_helper(node.value)
        assert val in self.exact_tokens, f"{node.value} is not a known literal"
        return Call(f"self.expect_token({self.exact_tokens[val]})", "_literal",
                    nodetype="GENERIC_TOKEN")

    def visit_Rhs(self, node):
        if node in self.cache:
            return self.cache[node].copy()
        if node.can_be_inlined:
            self.cache[node] = self.generate_call(node.alts[0].items[0])
        else:
            name = self.gen.artifical_rule_from_rhs(node)
            self.cache[node] = Call(f"self.{fn_name(name)}()", f"{name}_var")
        return self.cache[node].copy()

    def visit_NamedItem(self, node):
        call = self.generate_call(node.item)
        if node.name:
            call.var = node.name
        return call

    def lookahead(self, node, positive):
        call = self.generate_call(node.node)
        assert call.kind == "val", node
        return Call(f"self.lookahead({'true' if positive else 'false'}, |p| p.{call.expr[5:]})",
                    None, kind="bool")

    def visit_PositiveLookahead(self, node):
        return self.lookahead(node, True)

    def visit_NegativeLookahead(self, node):
        return self.lookahead(node, False)

    def visit_Forced(self, node):
        if isinstance(node.node, Leaf):
            val = ast.literal_eval(node.node.value)
            assert val in self.exact_tokens, f"{node.node.value} is not a known literal"
            return Call(f"self.expect_forced_token({self.exact_tokens[val]}, {rust_str(val)})",
                        "_literal", nodetype="GENERIC_TOKEN")
        if isinstance(node.node, Group):
            call = self.visit(node.node.rhs)
            return Call(f"{{ let _r = {call.expr}; self.expect_forced_result(_r, "
                        f"{rust_str(str(node.node.rhs))}) }}", "_literal")
        raise NotImplementedError(f"Forced tokens don't work with {node.node} nodes")

    def visit_Opt(self, node):
        call = self.generate_call(node.node)
        assert call.kind == "val", node
        return Call(call.expr, "_opt_var", kind="opt")

    def repeat(self, node, is_repeat1):
        if node in self.cache:
            return self.cache[node].copy()
        name = self.gen.artificial_rule_from_repeat(node.node, is_repeat1)
        self.cache[node] = Call(f"self.{fn_name(name)}()", f"{name}_var")
        return self.cache[node].copy()

    def visit_Repeat0(self, node):
        return self.repeat(node, False)

    def visit_Repeat1(self, node):
        return self.repeat(node, True)

    def visit_Gather(self, node):
        if node in self.cache:
            return self.cache[node].copy()
        name = self.gen.artifical_rule_from_gather(node)
        self.cache[node] = Call(f"self.{fn_name(name)}()", f"{name}_var")
        return self.cache[node].copy()

    def visit_Group(self, node):
        return self.generate_call(node.rhs)

    def visit_Cut(self, node):
        return Call("", "_cut_var", kind="cut")

    def generate_call(self, node):
        return super().visit(node)


class RustGen(ParserGenerator, GrammarVisitor):
    def __init__(self, grammar, tokens, exact_tokens, non_exact_tokens, file):
        super().__init__(grammar, set(tokens.values()), file)
        self.callmakervisitor = CallMaker(self, exact_tokens, non_exact_tokens)
        self.exact_tokens = exact_tokens
        self.cleanup = []

    def ret(self, val):
        self.print("self.level -= 1;")
        self.print(f"return {val};")

    def add_level(self):
        self.print("self.add_level();")

    def check_for_errors(self):
        self.print("if self.error_indicator {")
        with self.indent():
            self.ret("None")
        self.print("}")

    def generate(self, filename):
        self.collect_rules()
        self.print(f"// @generated by gen_rs.py from {os.path.basename(filename)}")
        self.print("#![allow(dead_code, unused_variables, unused_mut, unused_assignments, "
                   "clippy::all)]")
        self.rule_ids = {}
        for i, name in enumerate(self.all_rules, 1000):
            self.rule_ids[name] = i
        self.print()
        self.print("use super::parser::{Parser, Targets, Val};")
        self.print("use super::ast::{Kind, Const};")
        self.print("use super::lexer as tok;")
        self.print("use crate::error::ErrorKind;")
        self.print()
        self.emit_keywords()
        self.print()
        self.print("impl Parser {")
        with self.indent():
            for name, rule in list(self.all_rules.items()):
                self.print()
                self.visit(rule)
        self.print("}")

    def emit_keywords(self):
        self.print("/// The hard keywords and their token types (`reserved_keywords`).")
        self.print("pub(super) static KEYWORDS: &[(&str, i32)] = &[")
        with self.indent():
            for k, v in sorted(self.keywords.items(), key=lambda kv: kv[1]):
                self.print(f"({rust_str(k)}, {v}),")
        self.print("];")
        self.print()
        self.print("/// The soft keywords (`soft_keywords`), sorted.")
        self.print("pub(super) static SOFT_KEYWORDS: &[&str] = &[")
        with self.indent():
            for k in sorted(self.soft_keywords):
                self.print(f"{rust_str(k)},")
        self.print("];")

    # ---- rules ----

    def rule_comment(self, node):
        for line in str(node).splitlines():
            self.print(f"// {line}")

    def visit_Rule(self, node):
        is_loop = node.is_loop()
        is_gather = node.is_gather()
        rhs = node.flatten()
        self.rule_comment(node)
        name = fn_name(node.name)
        if node.left_recursive and node.leader:
            self.emit_memo_loop(node, name)
            name += "_raw"
        if node.name.endswith("without_invalid"):
            self.print(f"fn {name}(&mut self) -> Option<Val> {{")
            with self.indent():
                self.print("let _prev_call_invalid = self.call_invalid_rules;")
                self.print("self.call_invalid_rules = false;")
                self.print(f"let _r = self.{name}_inner();")
                self.print("self.call_invalid_rules = _prev_call_invalid;")
                self.print("_r")
            self.print("}")
            name += "_inner"
        # The start rules _PyPegen_parse calls.
        vis = "pub(super) " if node.name in ("file", "eval") else ""
        self.print(f"{vis}fn {name}(&mut self) -> Option<Val> {{")
        with self.indent():
            if is_loop:
                self.loop_body(node, rhs)
            else:
                self.default_body(node, rhs)
        self.print("}")

    def emit_memo_loop(self, node, name):
        rid = self.rule_ids[node.name]
        self.print(f"fn {name}(&mut self) -> Option<Val> {{")
        with self.indent():
            self.add_level()
            self.print("let mut _res: Option<Val> = None;")
            self.print(f"if let Some(_m) = self.is_memoized({rid}) {{")
            with self.indent():
                self.ret("_m")
            self.print("}")
            self.print("let _mark = self.mark;")
            self.print("let mut _resmark = self.mark;")
            self.print("loop {")
            with self.indent():
                self.print(f"self.update_memo(_mark, {rid}, _res.clone());")
                self.print("self.mark = _mark;")
                self.print(f"let _raw = self.{name}_raw();")
                self.print("if self.error_indicator {")
                with self.indent():
                    self.ret("None")
                self.print("}")
                self.print("if _raw.is_none() || self.mark <= _resmark {")
                with self.indent():
                    self.print("break;")
                self.print("}")
                self.print("_resmark = self.mark;")
                self.print("_res = _raw;")
            self.print("}")
            self.print("self.mark = _resmark;")
            self.ret("_res")
        self.print("}")

    def uses_extra(self, rhs):
        return any(alt.action and "EXTRA" in alt.action for alt in rhs.alts)

    def start_metadata(self):
        self.print("if self.mark == self.fill() && self.fill_token().is_err() {")
        with self.indent():
            self.print("self.error_indicator = true;")
            self.ret("None")
        self.print("}")

    def default_body(self, node, rhs):
        memoize = node.memo and not node.left_recursive
        rid = self.rule_ids[node.name]
        self.add_level()
        self.check_for_errors()
        self.print("let mut _res: Option<Val> = None;")
        if memoize:
            self.print(f"if let Some(_m) = self.is_memoized({rid}) {{")
            with self.indent():
                self.ret("_m")
            self.print("}")
        self.print("let _mark = self.mark;")
        if self.uses_extra(rhs):
            self.start_metadata()
        self.print("'done: {")
        with self.indent():
            for alt in rhs.alts:
                self.visit(alt, is_loop=False, is_gather=node.is_gather(), rulename=node.name)
            self.print("_res = None;")
        self.print("}")
        if memoize:
            self.print(f"self.insert_memo(_mark, {rid}, _res.clone());")
        self.print("self.level -= 1;")
        self.print("_res")

    def loop_body(self, node, rhs):
        is_repeat1 = node.name.startswith("_loop1")
        assert not (node.memo and not node.left_recursive)
        self.add_level()
        self.check_for_errors()
        self.print("let mut _res: Option<Val>;")
        self.print("let mut _mark = self.mark;")
        self.print("let mut _children: Vec<Val> = Vec::new();")
        if self.uses_extra(rhs):
            self.start_metadata()
        assert len(rhs.alts) == 1
        for alt in rhs.alts:
            self.visit(alt, is_loop=True, is_gather=node.is_gather(), rulename=node.name)
        if is_repeat1:
            self.print("if _children.is_empty() || self.error_indicator {")
            with self.indent():
                self.ret("None")
            self.print("}")
        self.print("self.level -= 1;")
        self.print("Some(Val::seq(_children))")

    # ---- alternatives ----

    def visit_Alt(self, node, is_loop, is_gather, rulename):
        if len(node.items) == 1 and str(node.items[0]).startswith("invalid_"):
            self.print(f"if self.call_invalid_rules {{ // {node}")
        else:
            self.print(f"{{ // {node}")
        with self.indent():
            self.check_for_errors()
            with self.local_variable_context():
                calls = []
                for item in node.items:
                    call = self.callmakervisitor.generate_call(item)
                    if call.var:
                        call.var = self.dedupe(call.var)
                    calls.append(call)
                names = list(self.local_variable_names)
            has_cut = any(c.kind == "cut" for c in calls)
            if has_cut:
                self.print("let mut _cut_var = false;")
            conds = []
            for c in calls:
                if c.kind == "val":
                    conds.append(f"let Some({c.var}) = {c.expr}")
                elif c.kind == "opt":
                    conds.append(f"let ({c.var}, true) = ({c.expr}, !self.error_indicator)")
                elif c.kind == "bool":
                    conds.append(c.expr)
                elif c.kind == "cut":
                    conds.append("{ _cut_var = true; true }")
            kw = "while" if is_loop else "if"
            self.print(f"{kw} {' && '.join(conds)} {{")
            with self.indent():
                for c in calls:
                    if c.kind == "opt":
                        self.print(f"let {c.var} = {c.var}.unwrap_or(Val::Null);")
                if node.action and "EXTRA" in node.action:
                    # _PyPegen_get_last_nonnwhitespace_token(p) == NULL
                    self.print("if self.mark == 0 {")
                    with self.indent():
                        self.ret("None")
                    self.print("}")
                valnames = [n for n in names if n != "_cut_var"]
                if node.action:
                    rust = cact.translate(node.action, valnames)
                    self.print(f"_res = ({rust}).opt();")
                    self.print("if (_res.is_none() || self.error_indicator) && self.err.is_some() {")
                    with self.indent():
                        self.print("self.error_indicator = true;")
                        self.ret("None")
                    self.print("}")
                else:
                    if len(names) > 1:
                        if is_gather:
                            assert len(names) == 2
                            self.print(f"_res = self.seq_insert_in_front({names[0]}, {names[1]}).opt();")
                        else:
                            self.print("_res = self.dummy_name().opt();")
                    else:
                        self.print(f"_res = {names[0]}.opt();")
                if is_loop:
                    self.print("_children.push(_res.unwrap_or(Val::Null));")
                    self.print("_mark = self.mark;")
                else:
                    self.print("break 'done;")
            self.print("}")
            self.print("self.mark = _mark;")
            if has_cut:
                self.print("if _cut_var {")
                with self.indent():
                    self.ret("None")
                self.print("}")
        self.print("}")


def main():
    out = sys.argv[1]
    grammar, _, _ = build_parser(os.path.join(CPY, "Grammar", "python.gram"))
    with open(os.path.join(CPY, "Grammar", "Tokens")) as f:
        all_tokens, exact, non_exact = generate_token_definitions(f)
    with open(out, "w") as f:
        gen = RustGen(grammar, all_tokens, exact, non_exact, f)
        gen.generate("python.gram")
    subprocess.run(["rustfmt", "--edition", "2024", out], check=True)


if __name__ == "__main__":
    main()
