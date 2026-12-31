"""How long the Rust crate takes to mark one submitted answer.

    cargo build --release -p rsympy --example api_lines
    python oracle/submit_time.py SEED N [LIMIT_MS]

A submit is all that a homework program calls for one answer: it reads the
typed text and the key, compares them, checks the form, and shows the answer.
`ordinary` answers are those of a course, a fifth of them mistyped. `heavy`
ones combine three functions or are identities of trigonometry. `hostile` ones
are texts that somebody types to stop the program. Prints percentiles and the
slowest, not the mean: one slow submit holds up a request. Run it alone on the
machine.
"""

import collections
import json
import subprocess
import sys

import homework_api as api

READ = {"implicit": True, "e": True, "only": ["x", "y", "a", "b", "t"]}
A, B = {"at": 0}, {"at": 1}

IDENTITIES = [
    (r"\sin(x)^{2} + \cos(x)^{2}", "1"), (r"\frac{\sin(2x)}{1 + \cos(2x)}", "tan(x)"), (r"\cos(x)^{4} - \sin(x)^{4}", "cos(2x)"), (r"\frac{1}{1 - \sin(x)} + \frac{1}{1 + \sin(x)}", "2sec(x)^2"),
    (r"\sin(x + y)\sin(x - y)", "sin(x)^2 - sin(y)^2"), (r"3\sin(x) - 4\sin(x)^{3}", "sin(3x)"), (r"\frac{\cos(x)}{1 - \sin(x)}", "sec(x) + tan(x)"), (r"\frac{1 - \cos(x)}{\sin(x)}", "tan(x/2)"),
    (r"\cos(x)\cos(2x)\cos(4x)", "sin(8x)/(8sin(x))"), (r"\frac{\sin(3x)}{\sin(x)} - \frac{\cos(3x)}{\cos(x)}", "2"), (r"\cos(5x)", "16cos(x)^5 - 20cos(x)^3 + 5cos(x)"), (r"\tan(x + y)", "(tan(x) + tan(y))/(1 - tan(x)tan(y))"),
]
nest = lambda a, b, n: a * n + "x" + b * n
HOSTILE = [
    "9^{9^{9^{9}}}", "2^{10^{12}}", "10^{10^{8}}", "x^{10^{30}}", "(x + 1)^{5000}", "(x + y + a + b + 1)^{60}", "(x + y + a + b + t)^{25}(x - y + a - b + t)^{25}", "99999999!", "((9!)!)!", r"\binom{10^{9}}{5 \cdot 10^{8}}",
    nest(r"\sin(", ")", 60), nest(r"\sin(", ")", 1000), nest(r"\sqrt{x + ", "}", 12), nest(r"\sqrt{x + ", "}", 200), nest(r"\frac{1}{1 + ", "}", 40), nest(r"\frac{1}{1 + ", "}", 400), "(" * 3000, nest("(", ")", 2000), nest("|", "|", 200), nest("-", "", 3000),
    " + ".join(rf"\sin({n}x)" for n in range(1, 60)), "".join(rf"\sin({n}x)" for n in range(1, 25)), "".join(rf"\cos({n}x + {n})" for n in range(1, 40)), " + ".join(rf"\frac{{1}}{{x + {n}}}" for n in range(1, 60)), " + ".join(rf"\frac{{{n}}}{{x^{{{n}}} + {n}}}" for n in range(1, 25)),
    " + ".join(rf"\sqrt{{x + {n}}}" for n in range(1, 30)), r"\frac{1}{" + " + ".join(rf"\sqrt{{{n}}}" for n in (2, 3, 5, 7, 11, 13, 17, 19)) + "}", " + ".join(f"x^{{{n}}}" for n in range(400)), "1" * 5000, "0." + "3" * 5000, r"\sqrt{" + "7" * 120 + "}", r"\sqrt{170141183460469231731687303715884105727 \cdot 162259276829213363391578010288127}",
    r"e^{e^{e^{e^{x}}}}", r"\ln(\ln(\ln(\ln(x))))", r"x^{x^{x^{x^{x}}}}", r"\sin(10^{10^{6}})", r"\tan(\frac{\pi}{65537})", r"\cos(\frac{\pi}{17}) + \cos(\frac{2\pi}{257})", r"(\sin(x) + \cos(x))^{40}", r"(\tan(x) + \sec(x))^{12}(\cot(x) + \csc(x))^{12}", r"\sqrt[7]{x + \sqrt[5]{y + \sqrt[3]{a + b}}} \cdot \sqrt[11]{t^{13} + x}", r"(x^{2} + 1)^{\frac{1}{3}}(x^{2} + 2)^{\frac{2}{7}}(x^{3} - 1)^{\frac{5}{11}}",
    r"\int_{0}^{1} \sin(x^{x}) dx", r"\int \frac{\ln(x)\sin(x)}{x^{5} + x + 1} dx", r"\sum_{n=1}^{\infty} \frac{1}{n^{3} + n + 1}", r"\lim_{x \to 0} \frac{\sin(\tan(x)) - \tan(\sin(x))}{x^{7}}",
]


def submit(typed, key, equation=None):
    """The steps for one answer; an equation is compared by one side."""
    if equation:
        return [["read_latex", equation[0], READ], ["read_latex", typed, READ], ["read", equation[1], READ], ["read", key, READ], ["sub", A, B], ["sub", {"at": 2}, {"at": 3}], ["equivalent", {"at": 4}, {"at": 5}], ["div", {"at": 4}, {"at": 5}], ["simplify", {"at": 7}], ["latex", {"at": 4}]]
    return [["read_latex", typed, READ], ["read", key, READ], ["equivalent", A, B], ["expand", A], ["expand", B], ["same", {"at": 3}, {"at": 4}], ["factor", A], ["nsimplify", A], ["numer", A], ["denom", A], ["gcd", {"at": 8}, {"at": 9}], ["subs", A, "x", 3], ["to_f64", {"at": 11}], ["latex", A], ["doit", A]]


def ordinary(q):
    key = q.shape()
    typed = q.typo((key if q.chance(.7) else q.shape())[1])
    if q.chance(.2):
        line = q.p(q.line_, q.quadratic)()
        return submit(typed, line[0], (line[1], key[0]))
    return submit(typed, key[0])


def heavy(q):
    if q.chance(.3):
        return submit(*q.p(*IDENTITIES))
    parts = [q.shape() for _ in range(3)]
    s, t = q.p("+", "-", r"\cdot"), q.p("+", "-", r"\cdot")
    key = f"({parts[0][0]}) {s} ({parts[1][0]}) {t} ({parts[2][0]})".replace(r"\cdot", "*")
    if q.chance(.4):
        parts[2] = q.shape()
    return submit(rf"\left({parts[0][1]}\right) {s} \left({parts[1][1]}\right) {t} \left({parts[2][1]}\right)", key)


def main():
    seed, count, limit = int(sys.argv[1]), int(sys.argv[2]), int((sys.argv[3:] or ["2000"])[0])
    q = [api.Questions(s) for s in range(seed, seed + count)]
    kinds = {"ordinary": [ordinary(x) for x in q], "heavy": [heavy(x) for x in q], "hostile": [submit(t, "x^2 + 1") for t in HOSTILE]}
    for kind, submits in kinds.items():
        r = subprocess.run([api.API, str(limit)], input="".join(json.dumps(s) + "\n" for s in submits), stdout=subprocess.PIPE, text=True)
        got = [json.loads(line) for line in r.stdout.splitlines()]
        assert len(got) == len(submits), f"the program ended after {len(got)} submits"
        total = sorted(sum(ms for _, ms in g) for g in got)
        at = lambda p: total[min(len(total) - 1, int(p * len(total)))]
        stopped = sum(any("time" in a for a, _ in g) for g in got)
        print(f"{kind}: {len(got)} submits, half below {at(.5):.1f} ms, 90% {at(.9):.1f}, 99% {at(.99):.1f}, 99.9% {at(.999):.1f}, longest {total[-1]:.1f}; {stopped} over the limit of {limit} ms")
        print(f"   {sum('e' not in g[0][0] for g in got)} typed texts and {sum('e' not in g[1][0] for g in got)} keys refused")
        steps = collections.defaultdict(float)
        for s, g in zip(submits, got):
            for (name, *_), (_, ms) in zip(s, g):
                steps[name] = max(steps[name], ms)
        print("   longest call:", ", ".join(f"{n} {ms:.1f}" for n, ms in sorted(steps.items(), key=lambda x: -x[1])[:8]))
        for g, s in sorted(zip(got, submits), key=lambda x: -sum(ms for _, ms in x[0]))[:6 if kind != "hostile" else 15]:
            slow = ", ".join(f"{step[0]} {ms:.0f}" for step, (_, ms) in sorted(zip(s, g), key=lambda x: -x[1][1])[:3])
            print(f"   {sum(ms for _, ms in g):.0f} ms ({slow}): {s[0][1][:110]}")


if __name__ == "__main__":
    main()
