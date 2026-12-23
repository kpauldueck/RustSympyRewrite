"""`exprenc`'s `vector` and `write` for the classes outside `from sympy import *`:
expressions are written the way the recordings of SymPy's tests write them
(suite/codec.py: such a class with its module), which testing::parse reads.
"""

import json
import pathlib
import sys

import exprenc

sys.path.insert(0, str(pathlib.Path(__file__).parent / "suite"))

import codec  # noqa: E402

exprenc.enc = lambda e: codec.Codec().text(e)
exprenc.dec = codec.dec_text

vector, enc, dec = exprenc.vector, exprenc.enc, exprenc.dec


def write(area, vectors, doc, short=None):
    """`exprenc.write`. `short` is `{name: object}`: the names stand for the
    encoded objects in the vectors, which tests/common/mod.rs undoes."""
    exprenc.write(area, vectors, doc)
    if not short:
        return
    path = exprenc.DIFF / f"core_{area}.json"
    body = json.loads(path.read_text())
    # (an object may hold others: the longest first)
    short = {k: json.dumps(enc(v))[1:-1] for k, v in short.items()}
    text = json.dumps(body["vectors"], indent=1, ensure_ascii=False)
    for name, long in sorted(short.items(), key=lambda kv: -len(kv[1])):
        assert name not in text
        text = text.replace(long, name)
    del body["vectors"]
    body = {**body, "short": short, "vectors": json.loads(text)}
    path.write_text(json.dumps(body, indent=1, ensure_ascii=False) + "\n")
