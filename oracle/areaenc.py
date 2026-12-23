"""`exprenc`'s `vector` and `write` for the classes outside `from sympy import *`:
expressions are written the way the recordings of SymPy's tests write them
(suite/codec.py: such a class with its module), which testing::parse reads.
"""

import pathlib
import sys

import exprenc

sys.path.insert(0, str(pathlib.Path(__file__).parent / "suite"))

import codec  # noqa: E402

exprenc.enc = lambda e: codec.Codec().text(e)
exprenc.dec = codec.dec_text

vector, write, enc, dec = exprenc.vector, exprenc.write, exprenc.enc, exprenc.dec
