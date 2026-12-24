"""Replays a recorded shard on SymPy itself, each event on its own.

    record.py runs this for every file it records. By hand:
    PYTHONHASHSEED=1 SYMPY_GROUND_TYPES=python PYTHON oracle/suite/verify.py \
        core/tests/test_add.py --explain

An event is replayed the way the Rust build replays it: its arguments are
read back from the recording and the operation runs from a fresh state,
under hash seeds 1 and 3 (the recording is made under seed 0). If SymPy then
gives another answer than the recorded one, there is no single answer to
copy, and the event is labelled `unstable`:

- "hash order" if seed 0 gives the recorded answer again;
- "history" if it does not, although record.py has asked the event from a
  fresh state too: the recording does not hold all that the answer hangs on.

So every event left without a label is one that SymPy, replayed from this
recording, answers as recorded. That also proves that the recording itself
loses nothing.

`--recheck` replays a shard that is verified already under the hash seed of
this run, and labels what differs from the recording there too:

    PYTHONHASHSEED=5 SYMPY_GROUND_TYPES=python PYTHON oracle/suite/verify.py \
        logic/tests/test_inference.py --recheck
"""

import argparse
import gzip
import json
import os
import pathlib
import signal
import subprocess
import sys
import types
import warnings

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))

# SymPy imports it at the first integral, and it makes two Dummies: an answer
# that depends on them is one of the first call in a process only.
import sympy.integrals.manualintegrate  # noqa: E402, F401

import codec  # noqa: E402
import exprenc  # noqa: E402

EVENTS = pathlib.Path(os.environ.get("RSYMPY_SUITE_EVENTS") or HERE / "events")
CHUNK = 400


def read(rel):
    with gzip.open(EVENTS / (rel[:-3] + ".jsonl.gz"), "rt", encoding="utf-8") as f:
        return f.read().split("\n")[:-1]


class Timeout(BaseException):
    pass


def perform(ev):
    """Runs the event; returns its outcome fields, as record.py writes them."""
    from record import IOPS, OPS, UOPS
    INPLACE = {k + "=" for k in IOPS}  # "<=" is also a comparison
    if ev["o"] != "op":
        INPLACE = ()
    from sympy.core.parameters import global_parameters as params
    exprenc.fresh_state()
    codec.reset_counts()
    codec.OBJECTS.clear()
    args = [codec.decode(a) for a in ev["a"]]
    kwargs = {k: codec.decode(v) for k, v in ev.get("k", {}).items()}
    op, name = ev["o"], ev["n"]
    func = codec.decode(ev["f"]) if op == "call" else None
    c = codec.Codec(codec.OBJECTS)
    before = c.encode(args[0]) if args else None
    ctx = ev.get("c", {})
    watch = args[0] if args and (op in ("method", "setitem") or name in INPLACE) and not isinstance(args[0], (type, exprenc.sp.Basic)) else None
    out = {}
    warned = []
    init = Warned.hook(warned)
    printed = sys.stdout = types.SimpleNamespace(text="", flush=lambda: None)
    printed.write = lambda s: setattr(printed, "text", printed.text + s)
    try:
        codec.apply_settings(ctx)
        exprenc.sp.Dummy._count = ctx.get("dummy_count", 0)
        params.evaluate = ctx.get("evaluate", True)
        params.distribute = ctx.get("distribute", True)
        params.exp_is_pow = ctx.get("exp_is_pow", False)
        if op == "call":
            r = func(*args, **kwargs)
        elif op == "method":
            r = getattr(args[0], name.rsplit(".", 1)[1])(*args[1:], **kwargs)
        elif op == "getattr":
            r = getattr(args[0], name.rsplit(".", 1)[1])
        elif op == "getitem":
            r = args[0][args[1]]
        elif op == "setitem":
            args[0][args[1]] = args[2]
            r = None
        elif op == "unary":
            r = UOPS[name](args[0])
        elif op == "bool":
            r = bool(args[0])
        elif op == "iter":
            r = iter(args[0])
        elif op == "cmp" and name.startswith("hash "):
            r = OPS[name[5:]](hash(args[0]), hash(args[1]))
        elif name in OPS:
            r = OPS[name](*args)
        else:
            r = IOPS[name[:-1]](*args)
        if "iter" in ev.get("r", {}):
            r = take(c, r, ev["r"])
        elif op == "setitem":
            r = None
        else:
            r = c.encode(r)
        if r is not None:
            out["r"] = r
    except Exception as exc:  # noqa: BLE001: the exception is the answer
        out["r"] = {"error": type(exc).__name__}
    finally:
        sys.stdout = sys.__stdout__
        params.evaluate, params.distribute, params.exp_is_pow = True, True, False
        codec.apply_settings({})
        Warned.unhook(init)
    # (record.py keeps what a call changes, not what the generator it gave
    # changes later)
    lazy = "iter" in ev.get("r", {})
    if watch is not None and "error" not in out.get("r", {}) and not lazy:
        after = c.encode(watch)
        if after != before:
            out["m"] = after
    if "error" not in out.get("r", {}) and not lazy:
        changed = codec.changed_arguments(c, ev, args, kwargs)
        if changed:
            out["ma"] = changed
    if warned:
        out["w"] = True
    if printed.text:
        out["p"] = printed.text
    return out


class Warned:
    @staticmethod
    def hook(seen):
        from sympy.utilities.exceptions import SymPyDeprecationWarning as W
        init = W.__init__

        def counted(self, *args, **kwargs):
            seen.append(1)
            init(self, *args, **kwargs)
        W.__init__ = counted
        return init

    @staticmethod
    def unhook(init):
        from sympy.utilities.exceptions import SymPyDeprecationWarning as W
        W.__init__ = init


def take(c, r, want):
    items, done, error = [], False, None
    try:
        for _ in range(len(want["iter"])):
            items.append(c.encode(next(r)))
        if want["done"]:
            try:
                next(r)
            except StopIteration:
                done = True
    except StopIteration:
        done = True
    except codec.Unencodable:
        raise
    except Exception as exc:  # noqa: BLE001
        error = type(exc).__name__
    out = {"iter": items, "done": done}
    if error or "error" in want:
        try:
            if not error:
                next(r)
        except Exception as exc:  # noqa: BLE001
            error = type(exc).__name__
        out["error"] = error
    return out


def matches(line):
    """(does SymPy give the recorded outcome, what it gave)"""
    ev = json.loads(line)
    recorded = {k: ev[k] for k in ("r", "m", "ma", "w", "p") if k in ev}
    try:
        got = perform(ev)
    except codec.Unencodable as exc:
        return False, f"unencodable: {exc}"
    except Exception as exc:  # noqa: BLE001
        return False, f"cannot replay: {type(exc).__name__}: {exc}"
    if recorded.get("w") != got.get("w"):
        # some warnings are given once only
        got.pop("w", None)
        if "w" in recorded:
            got["w"] = True
    got = codec.dumps(got)
    inputs = codec.dumps({k: v for k, v in ev.items() if k not in recorded})
    _, got = codec.number_dummies(inputs, got)
    if ev.get("u"):
        return codec.any_order(json.loads(got)) == codec.any_order(recorded), got
    return got == codec.dumps(recorded), got


def dict_order(line, got):
    """Whether SymPy gave the recorded outcome but for the order in which it
    filled its dicts."""
    ev = json.loads(line)
    recorded = {k: ev[k] for k in ("r", "m", "ma", "w", "p") if k in ev}
    try:
        return codec.any_order(json.loads(got)) == codec.any_order(recorded)
    except ValueError:  # (no outcome, or a text that is no expression)
        return False


def replay(lines, indices, limit):
    """{index: what SymPy gave} for the events whose outcome differs."""
    bad = {}
    todo = list(indices)
    while todo:
        chunk, todo = todo[:CHUNK], todo[CHUNK:]
        read_end, write_end = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(read_end)

            def expire(*_):
                raise Timeout

            signal.signal(signal.SIGPROF, expire)
            with os.fdopen(write_end, "w") as f:
                for i in chunk:
                    f.write(f"{i}\n")
                    f.flush()
                    signal.setitimer(signal.ITIMER_PROF, limit, 1.0)
                    try:
                        ok, got = matches(lines[i])
                    except Timeout:
                        ok, got = False, "timeout"
                    signal.setitimer(signal.ITIMER_PROF, 0)
                    f.write(f"{json.dumps([ok, None if ok else got])}\n")
            os._exit(0)
        os.close(write_end)
        with os.fdopen(read_end) as f:
            out = f.read().split("\n")[:-1]
        os.waitpid(pid, 0)
        for i, res in zip(out[::2], out[1::2]):
            ok, got = json.loads(res)
            if not ok:
                bad[int(i)] = got
        if len(out) < 2 * len(chunk):  # the child died: skip its event
            at = len(out) // 2
            bad[chunk[at]] = "the process died"
            todo = chunk[at + 1:] + todo
    return bad


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("rel")
    p.add_argument("--limit", type=float, default=60)
    p.add_argument("--explain", action="store_true",
                   help="list the differences instead of labelling them")
    p.add_argument("--recheck", action="store_true",
                   help="label the differences of a shard that is verified already")
    p.add_argument("--list", action="store_true", help=argparse.SUPPRESS)
    p.add_argument("--again", action="store_true", help=argparse.SUPPRESS)
    args = p.parse_args()
    warnings.simplefilter("ignore")
    codec.for_file(args.rel)
    codec._global_names()
    lines = read(args.rel)
    head = json.loads(lines[0])
    todo = [i for i in range(1, head["events"] + 1)
            if '"x":["' not in lines[i][:4000] or "x" not in json.loads(lines[i])]
    if args.again:
        first = json.loads(sys.stdin.read())
        print(json.dumps(replay(lines, first, args.limit)))
        return
    if args.list:  # for record.py: the lines on stdin are known to be good
        known = set(json.loads(sys.stdin.read()))
        todo = [i for i in todo if i not in known]
    bad = replay(lines, todo, args.limit)
    if args.explain:
        for i, got in bad.items():
            print(lines[i], "\n   GAVE", got, "\n")
        print(f"{len(bad)} of {len(todo)} events differ")
        return
    reasons = {}
    if bad:
        env = dict(os.environ, PYTHONHASHSEED="0")
        r = subprocess.run(
            [sys.executable, __file__, args.rel, "--again", "--limit", str(args.limit)],
            input=json.dumps(sorted(bad)), capture_output=True, text=True, env=env, check=True)
        again = json.loads(r.stdout)
        for i in sorted(bad):
            why = "history" if str(i) in again else "hash order"
            if "timeout" in (bad[i], again.get(str(i))):
                why = "too slow on its own"
            if why != "too slow on its own" and dict_order(lines[i], bad[i]):
                why = "dict order"
            reasons[i] = why
    if args.list:
        print(json.dumps(reasons))
        return
    for i, why in reasons.items():
        lines[i] = codec.unstable(lines[i], why)
    head["verified"] = True
    lines[0] = codec.dumps(head)
    from record import write_shard
    write_shard(args.rel, lines)


if __name__ == "__main__":
    main()
