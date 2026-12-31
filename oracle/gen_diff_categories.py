"""Differential vectors for sympy.categories.diagram_drawing.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_categories.py

Writes oracle/diff/core_categories.json, replayed by
crates/rsympy-core/tests/diff_categories.rs: random diagrams, laid out and
drawn. A diagram is written as the list of its morphisms `[domain,
codomain, name]` and the list of its conclusions `[names of the components,
names of the properties]`; a grid as the names of its objects, by rows. "print" prints the diagram and its morphisms.
"""

import random

from sympy import FiniteSet, latex, pretty
from sympy.categories import (CompositeMorphism, Diagram, DiagramGrid, IdentityMorphism,
                              NamedMorphism, Object, XypicDiagramDrawer)
from sympy.categories.diagram_drawing import ArrowStringDescription

from exprenc import vector, write


def build(morphisms, conclusions):
    """The diagram, its objects and its morphisms by name."""
    objects, by_name = {}, {}
    for d, c, name in morphisms:
        d, c = (objects.setdefault(o, Object(o)) for o in (d, c))
        by_name[name] = NamedMorphism(d, c, name) if name else IdentityMorphism(d)
    found = {}
    for names, props in conclusions:
        m = CompositeMorphism(*[by_name[n] for n in names])
        found[m] = FiniteSet(*props)
    return Diagram(list(by_name.values()), found), objects, by_name


def layout(morphisms, conclusions, groups, hints, one_hint):
    diagram, objects, by_name = build(morphisms, conclusions)
    if groups is not None:
        groups = [FiniteSet(*[objects[o] for o in g]) if isinstance(g, list)
                  else objects[g] for g in groups]
        if one_hint:
            # hints for each group, that keep the diagram's from it
            groups = {g: {"transpose": True} if i % 2 else None
                      for i, g in enumerate(groups)}
    return diagram, by_name, DiagramGrid(diagram, groups, **hints)


def grid(morphisms, conclusions, groups, hints, one_hint):
    g = layout(morphisms, conclusions, groups, hints, one_hint)[2]
    return [[g[i, j] and g[i, j].name for j in range(g.width)] for i in range(g.height)]


def printed(morphisms, conclusions, *_):
    diagram, _, by_name = build(morphisms, conclusions)
    composites = [CompositeMorphism(*[by_name[n] for n in names]) for names, _ in conclusions]
    out = []
    for o in [diagram, *by_name.values(), *composites]:
        out += [str(o), latex(o), pretty(o, use_unicode=False), pretty(o, use_unicode=True)]
    return out


def dashed(arrow):
    arrow.arrow_style = "{-->}"


def draw(morphisms, conclusions, groups, hints, one_hint, masked, format):
    diagram, by_name, g = layout(morphisms, conclusions, groups, hints, one_hint)
    drawer = XypicDiagramDrawer()
    drawer.arrow_formatters["unique"] = dashed
    masked = [by_name[m] for m in masked]
    return drawer.draw(diagram, g, masked, format)


def arrow(*args):
    a = ArrowStringDescription(*args[:-2])
    a.label_displacement, a.arrow_style = args[-2:]
    return str(a)


def case(rng, n, m):
    """`m` morphisms between `n` objects, with a few conclusions."""
    names = "ABCDEFGHIJ"[:n]
    morphisms = []
    for k in range(m):
        d, c = (rng.choice(names) for _ in "dc")
        morphisms.append([d, c, f"f_{k}" if rng.random() < 0.9 or d != c else ""])
    conclusions = []
    for d, c, name in morphisms:
        for d1, c1, name1 in morphisms:
            if name and name1 and c == d1 and rng.random() < 0.2:
                conclusions.append([[name, name1], rng.choice([[], ["unique"], ["iso", "unique"]])])
    return morphisms, conclusions[:3]


def vectors():
    rng = random.Random(1)
    out = []

    def add(morphisms, conclusions, groups=None, hints=None, one_hint=False, masked=()):
        args = [morphisms, conclusions, groups, hints or {}, one_hint]
        out.append(vector("grid", args, grid))
        out.append(vector("print", args, printed))
        out.append(vector("draw", [*args, list(masked), rng.choice(["", "@+1cm"])], draw))

    for n in range(1, 9):
        for _ in range(16):
            morphisms, conclusions = case(rng, n, rng.randint(1, 2 * n))
            if len(build(morphisms, conclusions)[0].premises) > 40:
                continue  # all compositions of the morphisms: slow
            hints = rng.choice([{}, {}, {"transpose": True}, {"layout": "sequential"},
                                {"layout": "sequential", "transpose": True}])
            masked = [m[2] for m in morphisms if m[2] and rng.random() < 0.1]
            add(morphisms, conclusions, hints=hints, masked=masked)
            if n >= 4:
                used = sorted({o for m in morphisms for o in m[:2]})
                cut = rng.randint(1, len(used))
                groups = [used[:cut], *([o] if rng.random() < 0.5 else o for o in used[cut:])]
                add(morphisms, conclusions, groups, hints, rng.random() < 0.3)
    # a triangle, a square, a cube, the five lemma, a line
    add([["A", "B", "f"], ["B", "C", "g"]], [[["f", "g"], ["unique"]]])
    add([["A", "B", "f"], ["B", "D", "g"], ["A", "C", "h"], ["C", "D", "k"]], [])
    corners = [f"{i:03b}" for i in range(8)]
    add([[a, b, f"m{a}{b}"] for a in corners for b in corners
         if a < b and sum(x != y for x, y in zip(a, b)) == 1], [])
    add([[r + str(i), r + str(i + 1), r.lower() + str(i)] for r in "AB" for i in range(1, 5)]
        + [[f"A{i}", f"B{i}", f"h{i}"] for i in range(1, 6)], [])
    add([[f"A{i}", f"A{i + 1}", f"f{i}"] for i in range(6)], [], hints={"layout": "sequential"})
    for args in [("mm", "", None, "", "", "d", "r", "_", "f", "", ""),
                 ("mm", "^", 12, "", "", "d", "r", "_", "f", "", ""),
                 ("cm", "_", 5, "u", "l", "", "", "^", "g", "(0.45)", "{-->}"),
                 ("cm", "", 5, "u", "", "dd", "", "^", "g", "", "{=>}"),
                 ("mm", "^", None, "", "", "d", "r", "_", "f", "", "")]:
        out.append(vector("arrow", args, arrow))
    return out


if __name__ == "__main__":
    write("categories", vectors(), __doc__.split("\n\n")[0])
