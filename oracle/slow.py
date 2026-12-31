"""Which inputs a vector generator leaves out because SymPy is slow on them.

The list is committed (`oracle/slow/<area>.json`), so that what a generator
writes does not depend on how fast or busy the machine is. After changing a
generator's inputs, bring its list up to date with

    FIND_SLOW=1 PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python \\
        .venv/bin/python oracle/gen_diff_<area>.py

on an idle machine: this measures CPU time and adds what is over the limit.
"""

import atexit
import contextlib
import json
import os
import pathlib
import re
import signal

from sympy import Basic, srepr

FIND = bool(os.environ.get("FIND_SLOW"))
DIR = pathlib.Path(__file__).parent / "slow"


class Slow(BaseException):
    """Not an `Exception`: SymPy must not catch it."""


def _expire(*_):
    raise Slow


def text(v):
    """A stable text for one argument of a call."""
    if isinstance(v, Basic):
        return re.sub(r", dummy_index=\d+", "", srepr(v))  # (it starts at a random number)
    if isinstance(v, (list, tuple)):
        return "[" + ", ".join(map(text, v)) + "]"
    return str(v)


class SlowList:
    def __init__(self, area):
        self.path = DIR / f"{area}.json"
        self.known = set(json.loads(self.path.read_text())) if self.path.exists() else set()
        if FIND:
            signal.signal(signal.SIGVTALRM, _expire)
            atexit.register(self.save)

    def save(self):
        DIR.mkdir(exist_ok=True)
        self.path.write_text(json.dumps(sorted(self.known), indent=1) + "\n")

    @contextlib.contextmanager
    def limit(self, key, seconds):
        """Raises Slow for a known slow input; with FIND_SLOW, also for one
        that takes more CPU time than `seconds`."""
        if key in self.known:
            raise Slow
        if not FIND:
            yield
            return
        signal.setitimer(signal.ITIMER_VIRTUAL, seconds)
        try:
            yield
        except Slow:
            self.known.add(key)
            raise
        finally:
            signal.setitimer(signal.ITIMER_VIRTUAL, 0)
