"""Packs the texts of a generated table for `rsympy-core/src/names.rs`: every
text once, and lists of them as numbers. A table of `&'static str` costs 16
bytes for each text and a relocation, which a program works off before `main`
and which keeps the page in memory for good.
"""

import json


class Pool:
    """The texts and the lists of numbers of one generated file."""

    def __init__(self, names=()):
        self.names, self.lists, self.known = {}, [], {}
        for name in names:
            self.name(name)

    def name(self, text):
        """The number that stands for a text."""
        return self.names.setdefault(text, len(self.names))

    def span(self, numbers):
        """`Span` of a list of numbers; equal lists are there once."""
        numbers = tuple(numbers)
        at = self.known.get(numbers) if numbers else 0
        if at is None:
            at = self.known[numbers] = len(self.lists)
            self.lists.extend(numbers)
        return f"Span {{ at: {at}, len: {len(numbers)} }}"

    def texts(self, texts):
        return self.span(map(self.name, texts))

    def pairs(self, pairs):
        """Of pairs of texts."""
        return self.span(self.name(text) for pair in pairs for text in pair)

    def rust(self, name="POOL"):
        """The lines that define the pool, once everything is in it."""
        assert len(self.names) < 1 << 16
        return ["/// The texts and lists of this file (`oracle/pack.py`).",
                f"pub(crate) static {name}: Pool = Pool {{",
                "    names: &[", *(f"        {json.dumps(n, ensure_ascii=False)}," for n in self.names), "    ],",
                "    lists: &[" + ", ".join(map(str, self.lists)) + "],",
                "};", ""]
