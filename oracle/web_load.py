"""Puts `examples/web.rs` under load, with hostile texts among honest ones.

    cargo build --release -p rsympy --example web
    python oracle/web_load.py [N] [CLIENTS] [HOSTILE_PER_1000]

Each client sends its next request when it has the last answer. Checks that each
honest answer is marked as it must be and that nothing is a mistake of ours;
prints how long the honest and the hostile ones waited, and the memory. Status 503 is
"too long to check", which on a busy machine can meet an honest one. `WEB` is
another program to test.
"""

import collections
import http.client
import json
import os
import pathlib
import random
import subprocess
import sys
import threading
import time
import urllib.parse

import submit_time

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEB = os.environ.get("WEB", str(ROOT / "target/release/examples/web"))


def request(i, per_1000):
    """Its kind, the page, the fields, and what the answer must have."""
    r = random.Random(i)
    a, b, c = r.randint(2, 12), r.randint(1, 12), r.randint(1, 30)
    if r.randrange(1000) < per_1000:
        t = r.choice(submit_time.HOSTILE)
        page = r.choice([("/read", {"text": t}), ("/mark", {"text": t, "key": "x**2 + 1", "form": "factored"}), ("/steps", {"problem": f"{t} = x", "lines": f"x = {t}"})])
        page[1]["symbols"] = "x y a b t"
        return "hostile", *page, None
    f, d = r.choice(["sin", "cos", "tan", "ln"]), r.choice([0, 0, 1])
    right, g = {"right": not d}, f.replace("ln", "log")
    return "honest", *r.choice([
        lambda: ("/read", {"text": rf"\frac{{{a}x + {b}}}{{\{f}({c}x)}}"}, {}),
        lambda: ("/mark", {"text": rf"x^{{2}} + {a + b + d}x + {a * b}", "key": f"(x + {a})*(x + {b})", "form": "expanded"}, right),
        lambda: ("/mark", {"text": rf"(x + {a})(x + {a + b + d})", "key": f"x**2 + {a + a + b}*x + {a * (a + b)}", "form": "factored"}, right),
        lambda: ("/mark", {"text": rf"{a + d}\{f}({b}x) + \frac{{{c}}}{{3}}", "key": f"{a}*{g}({b}*x) + {c}/3"}, right),
        lambda: ("/mark", {"text": rf"y = {a}x + {b + d}", "key": f"y - {b} = {a}*x"}, right),
        lambda: ("/mark", {"text": rf"{a + d} - {a}\cos(x)^{{2}}", "key": f"{a}*sin(x)**2"}, right),
        lambda: ("/mark", {"text": f"({a}x + {b}", "key": "x"}, {"error": "cannot read this: the bracket ( is not closed (character 1)", "at": 0}),
        lambda: ("/steps", {"problem": f"{a}x + {b} = {c}", "lines": f"{a}x = {c - b + d}\nx = \\frac{{{c - b}}}{{{a}}}"}, {"line": 1} if d else {}),
        lambda: ("/question", {"kind": r.choice(["derivative", "integral", "inverse", "system"]), "a": a, "b": b, "c": c}, {}),
        lambda: ("/figures", {"seen": f"{a} {b} {c}", "curve": f"({a}x + {c})/(x^2 - {b * b})"}, {}),
    ])()


def main():
    count, clients, per_1000 = map(int, (sys.argv[1:] + ["20000", "64", "20"][len(sys.argv) - 1:]))
    server = subprocess.Popen([WEB, "0"], stdout=subprocess.PIPE, text=True)
    address = server.stdout.readline().strip().removeprefix("http://")
    memory = lambda: int(next(x for x in open(f"/proc/{server.pid}/status") if x.startswith("RssAnon")).split()[1]) / 1024
    numbers, waited, statuses, wrong = iter(range(count)), collections.defaultdict(list), collections.Counter(), []

    def client():
        c = http.client.HTTPConnection(address, timeout=60)
        for i in numbers:
            kind, page, fields, want = request(i, per_1000)
            body = urllib.parse.urlencode(fields)
            start = time.perf_counter()
            c.request("POST", page, body)
            r = c.getresponse()
            text = r.read()
            waited[kind].append((time.perf_counter() - start) * 1000)
            statuses[kind, r.status] += 1
            got = json.loads(text)
            if r.status == 500 or want is not None and r.status != 503 and (r.status not in (200, 422) or not want.items() <= got.items()):
                wrong.append((fields, r.status, got))

    try:
        start = time.perf_counter()
        threads = [threading.Thread(target=client) for _ in range(clients)]
        [t.start() for t in threads]
        [t.join() for t in threads]
        took = time.perf_counter() - start
        print(f"{count} requests, {clients} at once: {count / took:.0f} per second")
        c = http.client.HTTPConnection(address)
        c.request("POST", "/memory", "")
        print(f"memory at the end: {memory():.0f} MB, {json.loads(c.getresponse().read())['in_use'] / 2**20:.0f} of them in use")
    finally:
        server.kill()
    for kind, ms in waited.items():
        ms.sort()
        at = lambda p: ms[min(len(ms) - 1, int(p * len(ms)))]
        print(f"{kind}: half below {at(.5):.0f} ms, 99% {at(.99):.0f}, 99.9% {at(.999):.0f}, longest {ms[-1]:.0f};", ", ".join(f"{n} with status {s}" for (k, s), n in sorted(statuses.items()) if k == kind))
    for fields, status, got in wrong[:10]:
        print(f"## {str(fields)[:300]}\n  {status} {str(got)[:300]}")
    print(len(wrong), "wrong of", sum(statuses.values()))
    sys.exit(bool(wrong) or sum(statuses.values()) != count)


if __name__ == "__main__":
    main()
