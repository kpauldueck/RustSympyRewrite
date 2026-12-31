"""Random scripts of plain Python, and what CPython prints for them.

    python oracle/gen_diff_python_code.py [SEED COUNT]

Writes `oracle/diff/python_code.json`: pairs of a script and what it prints,
or the class of the exception that ends it. `crates/rsympy/tests/python_code.rs`
runs each through both ways the interpreter has to run code (the evaluator, and
the trees of `parsing/pyrun/code.rs`): they must agree with each other and with
CPython. The random ones have no names of SymPy's; those of `bench/scripts.py`
and of `odd_arguments.py` come after them.
"""

import contextlib
import io
import json
import pathlib
import random
import resource
import sys

OUT = pathlib.Path(__file__).resolve().parent / "diff/python_code.json"
COUNT = 600


class Script:
    """Statements that mostly work: each name has a kind, whose first letter
    begins it (n: int, l: list of ints, d: dict, s: str, t: tuple of ints)."""

    def __init__(self, rng):
        self.rng = rng
        self.lines = []
        self.names = {"n": ["n0", "n1"], "l": ["l0"], "d": ["d0"], "s": ["s0"], "t": ["t0"]}
        self.functions = []  # (name, arity)
        self.generators = []
        self.made = 0

    def pick(self, *options):
        """One of them; the options are functions, so only that one runs."""
        return self.rng.choice(options)()

    def small(self):
        return str(self.rng.choice([0, 1, 1, 2, 3, 5, 7, -1, -2, 10, 2**31, 2**62, 2**63 - 1]))

    def number(self, depth=2):
        name = lambda: self.rng.choice(self.names["n"])
        if depth == 0:
            return self.pick(name, name, self.small)
        n = lambda: self.number(depth - 1)
        op = lambda: self.rng.choice(["+", "-", "*", "+", "-", "%", "//", "&", "|", "^"])
        options = [
            name, name, self.small,
            lambda: f"({n()} {op()} {n()})",
            lambda: f"({n()} {op()} {n()})",
            lambda: f"(-{n()})",
            lambda: f"abs({n()})",
            lambda: f"{self.rng.choice(['min', 'max'])}({n()}, {n()})",
            lambda: f"len({self.any('ldst')})",
            lambda: f"sum({self.list(depth - 1)})",
            lambda: f"{self.any('lt')}[{n()} % 3]",
            lambda: f"{self.any('lt')}[{n()}]",
            lambda: f"{self.any('d')}.get({n()}, {n()})",
            lambda: f"{self.any('d')}[{n()}]",
            lambda: f"({n()} if {self.test(depth - 1)} else {n()})",
            lambda: f"int({self.test(depth - 1)})",
            lambda: f"sum({n()} for i in range({self.rng.randrange(5)}) if {self.test(depth - 1, ['i'])})",
            lambda: f"{self.any('l')}.count({n()})",
        ]
        if self.functions:
            def call():
                f, arity = self.rng.choice(self.functions)
                args = [n() for _ in range(arity)]
                if self.rng.random() < 0.15:
                    args = args[:-1] + ["*[1]"]
                elif self.rng.random() < 0.05:
                    args.append("1")
                return f"{f}({', '.join(args)})"
            options += [call] * 3
        if self.generators:
            options.append(lambda: f"sum({self.rng.choice(self.generators)}({n()} % 6))")
        return self.pick(*options)

    def any(self, kinds):
        return self.rng.choice(self.names[self.rng.choice(kinds)])

    def test(self, depth=2, more=()):
        n = lambda: self.rng.choice([*more, None]) or self.number(max(depth - 1, 0))
        ops = ["<", "<=", ">", ">=", "==", "!="]
        op = lambda: self.rng.choice(ops)
        simple = lambda: f"{n()} {op()} {n()}"
        if depth <= 0:
            return simple()
        t = lambda: self.test(depth - 1, more)
        return self.pick(
            simple, simple, simple,
            lambda: f"{n()} {op()} {n()} {op()} {n()}",
            lambda: f"({t()} {self.rng.choice(['and', 'or'])} {t()})",
            lambda: f"not {t()}",
            lambda: f"{n()} {self.rng.choice(['in', 'not in'])} {self.any('ldt')}",
            lambda: self.any("ldst"),
            lambda: f"{self.any('ldst')} is None",
        )

    def list(self, depth=2):
        n = lambda: self.number(max(depth - 1, 0))
        return self.pick(
            lambda: self.any("l"),
            lambda: f"[{', '.join(n() for _ in range(self.rng.randrange(5)))}]",
            lambda: f"[{n()} for i in range({self.rng.randrange(6)})]",
            lambda: f"[i * j + {n()} for i in range(3) for j in {self.any('lt')}[:3] if {self.test(1, ['i', 'j'])}]",
            lambda: f"[i for i in {self.any('ldt')} if {self.test(1, ['i'])}]",
            lambda: f"sorted({self.any('ldt')})",
            lambda: f"list({self.any('d')}.values())",
            lambda: f"{self.any('l')}[{n()} % 3:]",
            lambda: f"{self.any('l')} + {self.any('l')}",
        )

    def value(self, kind):
        n = self.number
        if kind == "n":
            return n()
        if kind == "l":
            return self.list()
        if kind == "d":
            return self.pick(
                lambda: f"{{{n(1)}: {n(1)}, {n(1)}: {n(1)}}}",
                lambda: f"{{i: {n(1)} for i in {self.any('lt')}}}",
                lambda: f"dict(enumerate({self.any('lt')}))",
            )
        if kind == "s":
            return self.pick(
                lambda: f"str({n(1)})",
                lambda: f"f'{{{n(0)}}}-{{{self.any('nst')}}}'",
                lambda: f"{self.any('s')} + 'ab'",
                lambda: f"{self.any('s')}[{n(0)} % 2:]",
                lambda: f"', '.join(str(i) for i in {self.any('lt')})",
            )
        return f"({n(1)}, {n(1)}, {n(1)})"

    def put(self, depth, line):
        self.lines.append("    " * depth + line)

    def fresh(self, kind):
        self.made += 1
        return f"{kind}{self.made + 1}"

    def block(self, depth, loop, size=3):
        before = {k: list(v) for k, v in self.names.items()}
        for _ in range(self.rng.randint(1, size)):
            self.statement(depth, loop)
        self.names = before

    def statement(self, depth, loop=False):
        kind = self.rng.choice("nnnldst")
        put = lambda line: self.put(depth, line)

        def let():
            if self.rng.random() < 0.4:
                v, name = self.value(kind), self.fresh(kind)
                put(f"{name} = {v}")
                self.names[kind].append(name)
            else:
                put(f"{self.any(kind)} = {self.value(kind)}")

        def change():
            put(f"{self.any('n')} {self.rng.choice(['+=', '-=', '*=', '%=', '//='])} {self.number(1)}")

        def item():
            put(self.pick(
                lambda: f"{self.any('l')}[{self.number(1)} % 3] = {self.number(1)}",
                lambda: f"{self.any('l')}[{self.number(0)} % 2] += {self.number(1)}",
                lambda: f"{self.any('d')}[{self.number(1)}] = {self.number(1)}",
                lambda: f"{self.any('d')}[{self.number(0)}] -= {self.number(1)}",
                lambda: f"{self.any('l')}.append({self.number(1)})",
                lambda: f"{self.any('l')} += {self.list(1)}",
                lambda: f"{self.any('l')}.pop()",
            ))

        def swap():
            a, b = self.any("n"), self.any("n")
            put(self.pick(
                lambda: f"{a}, {b} = {b}, {a}",
                lambda: f"{a}, {b} = {self.number(1)}, {self.number(1)}",
                lambda: f"{a}, {b}, _ = {self.any('t')}",
                lambda: f"{a} = {b} = {self.number(1)}",
                lambda: f"{a}, *_ = {self.any('lt')}",
            ))

        def when():
            put(f"if {self.test()}:")
            self.block(depth + 1, loop)
            if self.rng.random() < 0.5:
                put("else:")
                self.block(depth + 1, loop)

        def leave():
            if loop:
                put(f"if {self.test()}:")
                self.put(depth + 1, self.rng.choice(["break", "continue"]))
            else:
                show()

        def through():
            i = self.fresh("n")
            over = self.pick(
                lambda: f"range({self.rng.randrange(7)})",
                lambda: f"range({self.rng.randrange(7)}, {self.rng.randrange(-3, 4)}, -1)",
                lambda: f"list({self.any('ldt')})",
                lambda: f"{self.any('t')}",
                lambda: f"{self.any('l')}[:4]",
            )
            if self.rng.random() < 0.3:
                j = self.fresh("n")
                put(f"for {i}, {j} in enumerate({over}):")
                inside = [i, j]
            else:
                put(f"for {i} in {over}:")
                inside = [i]
            self.names["n"] += inside
            self.block(depth + 1, True)
            for name in inside:
                self.names["n"].remove(name)
            if self.rng.random() < 0.2:
                put("else:")
                self.block(depth + 1, loop, 1)

        def repeat():
            i = self.fresh("w")
            put(f"{i} = 0")
            put(f"while {i} < {self.rng.randrange(1, 7)}:")
            self.put(depth + 1, f"{i} += 1")
            self.block(depth + 1, True)

        def guard():
            put("try:")
            self.block(depth + 1, loop)
            put(f"except {self.rng.choice(['(KeyError, IndexError)', 'ZeroDivisionError', 'Exception'])} as e:")
            self.put(depth + 1, "print(type(e).__name__)")

        def show():
            put(f"print({self.any('nldst')}, {self.number(1)})")

        nested = [when, when, through, through, repeat, guard] if depth < 3 else []
        self.pick(let, let, let, change, change, item, item, swap, show, leave, *nested)

    def function(self):
        name, arity = self.fresh("f"), self.rng.randint(1, 3)
        saved, self.names = self.names, {k: list(v) for k, v in self.names.items()}
        functions, self.functions = self.functions, []  # (no endless recursion)
        args = [f"n{10 * self.made + i}" for i in range(arity)]
        changed = self.rng.random() < 0.3
        default = "=2" if self.rng.random() < 0.2 else ""
        self.put(0, f"def {name}({', '.join(args)}{default}):")
        if changed:
            self.put(1, "global n0")
        else:
            # (its own from here on)
            own = {"n0": "0", "n1": args[0], "l0": "[1, 2, 3]", "d0": "{1: 2}", "s0": "'x'", "t0": "(3, 1, 2)"}
            for k, v in own.items():
                self.put(1, f"{k} = {v}")
        self.names = {"n": args + ["n0"] + ([] if changed else ["n1"]), "l": ["l0"], "d": ["d0"], "s": ["s0"], "t": ["t0"]}
        if changed:
            self.names["l"] = ["l1"]
            self.put(1, "l1 = list(l0)")
            for k in "dst":
                self.put(1, f"{k}1 = {k}0")
                self.names[k] = [f"{k}1"]
        for _ in range(self.rng.randint(1, 4)):
            self.statement(1)
        if self.rng.random() < 0.3:
            self.put(1, f"if {args[0]} > 0 and {args[0]} < 9:")
            again = [f"{args[0]} - 1", *args[1:]]
            self.put(2, f"return {name}({', '.join(again)}) + {self.number(1)}")
        self.put(1, f"return {self.number()}")
        self.names, self.functions = saved, [*functions, (name, arity)]

    def generator(self):
        name = self.fresh("g")
        self.put(0, f"def {name}(m):")
        self.put(1, "n0, n1, l0, t0, d0, s0 = m, 1, [1, 2], (1, 2, 3), {1: 1}, 'y'")
        functions, self.functions = self.functions, []
        saved, self.names = self.names, {"n": ["m", "n0", "n1"], "l": ["l0"], "d": ["d0"], "s": ["s0"], "t": ["t0"]}
        self.put(1, "for k in range(m):")
        self.names["n"].append("k")
        self.statement(2, True)
        self.put(2, f"if {self.test()}:")
        self.put(3, f"yield {self.number(1)}")
        if self.rng.random() < 0.5:
            self.put(2, f"yield {self.number(1)}")
        if self.rng.random() < 0.3:
            self.put(1, f"yield from {self.any('lt')}")
        self.names, self.functions = saved, functions
        self.generators.append(name)

    def cls(self):
        name = self.fresh("C")
        n = self.number
        saved, self.names = self.names, {"n": ["self.a", "self.b", "o.a", "o.b"], "l": ["l0"], "d": ["d0"], "s": ["s0"], "t": ["t0"]}
        op = self.rng.choice("+-*")
        self.lines += [
            f"class {name}:",
            "    made = 0",
            "    def __init__(self, a, b=1):",
            "        self.a, self.b = a, b",
            f"        {name}.made += 1",
            "    def __add__(self, o):",
            "        if not hasattr(o, 'a'):",
            "            return NotImplemented",
            f"        return {name}(self.a {op} o.a, {n(1)})",
            "    def mix(self, o):",
            f"        self.a += {n(1)}",
            f"        return {n()}",
            "    def __eq__(self, o):",
            "        return self.a == o.a",
            "    def __len__(self):",
            "        return abs(self.b) % 3",
            "    @property",
            "    def twice(self):",
            "        return 2 * self.a",
        ]
        self.names = saved
        self.lines += [
            f"x, y = {name}({n(0)}), {name}({n(0)}, {n(0)})",
            f"for i in range({self.rng.randrange(1, 5)}):",
            "    x = x + y",
            "    y.b -= i",
            f"    if {self.rng.choice(['x == y', 'x', 'not y', 'x.mix(y) > 3'])}:",
            "        print(i, x.a, x.b)",
            f"print(x.a, x.b, y.a, y.b, x.twice, {name}.made, x.mix(y), [(z.a, len(z)) for z in (x, y)])",
        ]

    def text(self):
        self.lines += ["n0, n1 = 3, 5", "l0, d0 = [4, 1, 3], {1: 2, 3: 4}", "s0, t0 = 'abc', (1, 2, 3)"]
        parts = [lambda: self.statement(0)] * 6 + [self.function] * 2 + [self.generator, self.cls]
        for _ in range(self.rng.randint(3, 9)):
            self.rng.choice(parts)()
        self.lines.append("print(n0, n1, l0, d0, s0, t0)")
        return "\n".join(self.lines) + "\n"


def printed(text):
    """What it prints, and the class of the error it ends with."""
    out = io.StringIO()
    try:
        with contextlib.redirect_stdout(out):
            exec(compile(text, "<script>", "exec"), {"__name__": "__main__"})
    except Exception as e:
        return [out.getvalue(), type(e).__name__]
    return [out.getvalue(), None]


def main():
    # (a list can double in every round of a loop)
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))
    seed, count = map(int, sys.argv[1:] or (1, COUNT))
    rng = random.Random(seed)
    cases = []
    while len(cases) < count:
        text = Script(rng).text()
        try:
            shown = printed(text)
        except MemoryError:
            continue
        if shown[1] == "MemoryError" or "MemoryError" in shown[0]:
            continue
        # (most should run to the end; huge numbers only cost time)
        if len(shown[0]) < 3000 and (shown[1] is None or rng.random() < 0.3):
            cases.append([text, *shown])
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "bench"))
    from scripts import SCRIPTS

    for text in SCRIPTS.values():
        text = "from sympy import *\n" + text
        cases.append([text, *printed(text)])
    import odd_arguments

    cases += [[text, *printed(text)] for text in odd_arguments.scripts()]
    OUT.write_text(json.dumps(cases, indent=0) + "\n")
    ended = sum(c[2] is None for c in cases)
    print(f"wrote {OUT}: {len(cases)} scripts, {ended} without an error")


if __name__ == "__main__":
    main()
