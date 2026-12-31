"""A renderer of matplotlib that writes down what it is told to draw."""

import math

import matplotlib
import matplotlib.figure
from matplotlib.backend_bases import FigureCanvasBase, RendererBase

matplotlib.rcdefaults()
matplotlib.use("agg")


def number(x):
    x = float(x)
    if not math.isfinite(x):
        return "nan"
    x = round(x, 3) + 0.0
    return repr(int(x)) if x == int(x) else repr(x)


def colour(c):
    if c is None or len(c) == 4 and c[3] == 0:
        return "none"
    c = [*c, 1.0][:4]
    return "#" + "".join(f"{math.floor(float(v) * 255 + 0.5):02x}" for v in c)


class Renderer(RendererBase):
    """Each path and each text is a line."""

    def __init__(self, width, height, dpi):
        super().__init__()
        self.width, self.height, self.dpi = width, height, dpi
        self.lines = []

    def get_canvas_width_height(self):
        return self.width, self.height

    def points_to_pixels(self, points):
        return points * self.dpi / 72

    def flipy(self):
        return False

    def clip(self, gc):
        box = gc.get_clip_rectangle()
        path, trans = gc.get_clip_path()
        if box is None and path is not None:
            box = path.get_extents(trans)
        return " clip=" + ",".join(number(v) for v in box.extents) if box is not None else ""

    def draw_path(self, gc, path, transform, rgbFace=None):
        if not len(path.vertices):
            return
        points = transform.transform(path.vertices)
        codes = path.codes
        if codes is None:
            codes = [1] + [2] * (len(points) - 1)
        letters = {0: "S", 1: "M", 2: "L", 3: "Q", 4: "C", 79: "Z"}
        text = []
        for (x, y), c in zip(points, codes):
            text.append("Z" if c == 79 else letters[int(c)] + number(x) + "," + number(y))
        alpha = gc.get_alpha() if gc.get_forced_alpha() else None
        edge = tuple(gc.get_rgb())
        face = None if rgbFace is None else tuple(rgbFace)
        if alpha is not None:
            edge = (*edge[:3], alpha)
            face = face and (*face[:3], alpha)
        width = self.points_to_pixels(gc.get_linewidth())
        line = f"path face={colour(face)}"
        if width and colour(edge) != "none":
            line += f" edge={colour(edge)} width={number(width)} cap={gc.get_capstyle()} join={gc.get_joinstyle()}"
            offset, dashes = gc.get_dashes()
            if dashes is not None:
                line += " dash=" + ",".join(number(self.points_to_pixels(d)) for d in [offset, *dashes])
        line += self.clip(gc) + ("" if gc.get_antialiased() else " hard") + f" snap={gc.get_snap()} " + " ".join(text)
        self.lines.append(line)

    def draw_text(self, gc, x, y, s, prop, angle, ismath=False, mtext=None):
        if not s.strip():
            return
        size = self.points_to_pixels(prop.get_size_in_points())
        self.lines.append(f"text {number(x)},{number(y)} size={number(size)} angle={number(angle)} "
                          f"colour={colour(gc.get_rgb())}{self.clip(gc)} {s}")


def renderer(fig):
    return Renderer(*fig.bbox.size, fig.dpi)


# (layouts measure text without hinting as well)
matplotlib.figure.Figure._get_renderer = renderer


def log(fig, dpi=None):
    """The lines that drawing the figure gives, y upwards, in pixels."""
    old = fig.dpi
    fig._original_dpi = old
    if dpi:
        fig.dpi = dpi
    canvas = FigureCanvasBase(fig)
    out = renderer(fig)
    fig.draw(out)
    del canvas
    fig.dpi = old
    return out.lines
