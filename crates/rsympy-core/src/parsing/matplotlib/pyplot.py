# `matplotlib.pyplot` and `matplotlib.gridspec`, as far as they only put
# other things together. (_figures: the open ones, the active one last)

import os
import warnings
from matplotlib.pyplot import _tool

_figures = []

def get_fignums():
    return sorted([n for n, f in _figures])

def figure(num=None, figsize=None, dpi=None, facecolor=None, edgecolor=None, **kwargs):
    from matplotlib.figure import Figure
    if isinstance(num, Figure):
        for i, (n, f) in enumerate(_figures):
            if f is num:
                _figures.append(_figures.pop(i))
                return f
        raise NotImplementedError('a figure that pyplot does not know')
    numbers = get_fignums()
    if num is None:
        num = max(numbers) + 1 if numbers else 1
    for i, (n, f) in enumerate(_figures):
        if n == num:
            _figures.append(_figures.pop(i))
            return f
    if len(numbers) == 20:
        warnings.warn(
            "More than 20 figures have been opened. Figures created through the pyplot interface "
            "(`matplotlib.pyplot.figure`) are retained until explicitly closed and may consume too "
            "much memory. (To control this warning, see the rcParam `figure.max_open_warning`). "
            "Consider using `matplotlib.pyplot.close()`.", RuntimeWarning)
    fig = Figure(figsize=figsize, dpi=dpi, facecolor=facecolor, edgecolor=edgecolor, **kwargs)
    _figures.append((num, fig))
    return fig

def gcf():
    return _figures[-1][1] if _figures else figure()

def gca():
    return gcf().gca()

def sca(ax):
    figure(ax.figure).sca(ax)

def close(fig=None):
    if fig is None:
        if _figures:
            _figures.pop()
    elif isinstance(fig, str) and fig == 'all':
        _figures.clear()
    else:
        for i, (n, f) in enumerate(_figures):
            if f is fig or isinstance(fig, int) and n == fig:
                _figures.pop(i)
                break

def clf():
    gcf().clear()

def show(*args, **kwargs):
    if _figures:
        warnings.warn('FigureCanvasAgg is non-interactive, and thus cannot be shown', UserWarning)

def savefig(*args, **kwargs):
    return gcf().savefig(*args, **kwargs)

def tight_layout(**kwargs):
    gcf().tight_layout(**kwargs)

def subplot(*args, **kwargs):
    fig = gcf()
    ax = _tool('find', fig, *args)
    if ax is None or kwargs:
        ax = fig.add_subplot(*args, **kwargs)
    return ax

def subplots(nrows=1, ncols=1, subplot_kw=None, **kwargs):
    import numpy
    fig = figure(**kwargs)
    axes = [fig.add_subplot(nrows, ncols, i + 1, **(subplot_kw or {})) for i in range(nrows*ncols)]
    if len(axes) == 1:
        return fig, axes[0]
    out = numpy.empty(len(axes), dtype=object)
    for i, ax in enumerate(axes):
        out[i] = ax
    return fig, out if nrows == 1 or ncols == 1 else out.reshape(nrows, ncols)

def plot(*args, **kwargs):
    return gca().plot(*args, **kwargs)

def fill(*args, **kwargs):
    return gca().fill(*args, **kwargs)

def fill_between(*args, **kwargs):
    return gca().fill_between(*args, **kwargs)

def contour(*args, **kwargs):
    return gca().contour(*args, **kwargs)

def contourf(*args, **kwargs):
    return gca().contourf(*args, **kwargs)

def text(*args, **kwargs):
    return gca().text(*args, **kwargs)

def annotate(*args, **kwargs):
    return gca().annotate(*args, **kwargs)

def axhline(*args, **kwargs):
    return gca().axhline(*args, **kwargs)

def axvline(*args, **kwargs):
    return gca().axvline(*args, **kwargs)

def grid(*args, **kwargs):
    gca().grid(*args, **kwargs)

def legend(*args, **kwargs):
    return gca().legend(*args, **kwargs)

def xlabel(label, fontdict=None, labelpad=None, **kwargs):
    return gca().set_xlabel(label, fontdict=fontdict, labelpad=labelpad, **kwargs)

def ylabel(label, fontdict=None, labelpad=None, **kwargs):
    return gca().set_ylabel(label, fontdict=fontdict, labelpad=labelpad, **kwargs)

def title(label, fontdict=None, **kwargs):
    return gca().set_title(label, fontdict=fontdict, **kwargs)

def xscale(value, **kwargs):
    gca().set_xscale(value, **kwargs)

def yscale(value, **kwargs):
    gca().set_yscale(value, **kwargs)

def xlim(*args, **kwargs):
    ax = gca()
    return ax.set_xlim(*args, **kwargs) if args or kwargs else ax.get_xlim()

def ylim(*args, **kwargs):
    ax = gca()
    return ax.set_ylim(*args, **kwargs) if args or kwargs else ax.get_ylim()

class GridSpec:
    def __init__(self, nrows, ncols):
        self._nrows, self._ncols = nrows, ncols

    def __getitem__(self, key):
        rows, cols = self._nrows, self._ncols
        def span(k, size):
            if isinstance(k, slice):
                inside = list(range(size))[k]
                if inside:
                    return inside[0], inside[-1]
            else:
                i = k + size if k < 0 else k
                if 0 <= i < size:
                    return i, i
            raise IndexError(f'index {k} is out of bounds for axis with size {size}')
        if isinstance(key, tuple):
            r, c = key
            return SubplotSpec(rows, cols, span(r, rows), span(c, cols))
        a, b = span(key, rows*cols)
        return SubplotSpec(rows, cols, (a//cols, b//cols), (a % cols, b % cols))

class SubplotSpec:
    def __init__(self, rows, cols, r, c):
        self._rows, self._cols = rows, cols
        self._r0, self._r1 = r
        self._c0, self._c1 = c

    def _key(self):
        return self._rows, self._cols, self._r0, self._r1, self._c0, self._c1

    def __eq__(self, other):
        return isinstance(other, SubplotSpec) and self._key() == other._key()

    def __hash__(self):
        return hash(self._key())

class ImageComparisonFailure(AssertionError):
    pass


def compare_images(expected, actual, tol, in_decorator=False):
    actual, expected = str(actual), str(expected)
    if not os.path.exists(actual):
        raise Exception(f"Output image {actual} does not exist.")
    if not os.path.exists(expected):
        raise OSError(f'Baseline image {expected!r} does not exist.')
    base, ext = os.path.splitext(actual)
    diff = f'{base}-failed-diff{ext}'
    first, second, rms = _tool('compare', expected, actual, tol, diff)
    if first != second:
        raise ImageComparisonFailure(
            f"Image sizes do not match expected size: {first} "
            f"actual size {second}")
    if rms <= tol:
        return None
    if in_decorator:
        return dict(rms=rms, expected=expected, actual=actual, diff=diff, tol=tol)
    return '\n  '.join(['Error: Image files did not match.',
                        f'RMS Value: {rms}',
                        f'Expected:  \n    {expected}',
                        f'Actual:    \n    {actual}',
                        f'Difference:\n    {diff}',
                        f'Tolerance: \n    {tol}'])
