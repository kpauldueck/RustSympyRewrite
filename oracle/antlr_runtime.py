"""Makes the antlr4 runtime importable for the generators that need it.

It is not in requirements.txt, because installing it changes what SymPy's own
tests do. Run those generators in an environment that has it
(suite/requirements-extra.txt), or let ./ci.sh put it into oracle/.antlr4.
"""

import pathlib
import sys

sys.path.append(str(pathlib.Path(__file__).resolve().parent / ".antlr4"))

try:
    import antlr4  # noqa: E402, F401
except ImportError:
    sys.exit("needs antlr4-python3-runtime==4.11.1: "
             "pip install --target oracle/.antlr4 antlr4-python3-runtime==4.11.1")
