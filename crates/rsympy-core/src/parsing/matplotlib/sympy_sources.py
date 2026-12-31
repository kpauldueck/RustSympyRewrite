#: sympy.physics.control.control_plots
from sympy.physics.control.control_plots import bode_magnitude_numerical_data
from sympy.physics.control.control_plots import bode_phase_numerical_data
from sympy.physics.control.control_plots import impulse_response_numerical_data
from sympy.printing.latex import latex
import matplotlib.pyplot as plt
from sympy.physics.control.control_plots import pole_zero_numerical_data
from sympy.physics.control.control_plots import ramp_response_numerical_data
from sympy.physics.control.control_plots import step_response_numerical_data
def pole_zero_plot(system, pole_color='blue', pole_markersize=10, zero_color='orange', zero_markersize=7, grid=True, show_axes=True, show=True, **kwargs):
    zeros, poles = pole_zero_numerical_data(system)
    zero_real = [i.real for i in zeros]
    zero_imag = [i.imag for i in zeros]
    pole_real = [i.real for i in poles]
    pole_imag = [i.imag for i in poles]
    plt.plot(pole_real, pole_imag, 'x', mfc='none', markersize=pole_markersize, color=pole_color)
    plt.plot(zero_real, zero_imag, 'o', markersize=zero_markersize, color=zero_color)
    plt.xlabel('Real Axis')
    plt.ylabel('Imaginary Axis')
    plt.title(f'Poles and Zeros of ${latex(system)}$', pad=20)
    if grid:
        plt.grid()
    if show_axes:
        plt.axhline(0, color='black')
        plt.axvline(0, color='black')
    if show:
        plt.show()
        return
    return plt
def step_response_plot(system, color='b', prec=8, lower_limit=0, upper_limit=10, show_axes=False, grid=True, show=True, **kwargs):
    x, y = step_response_numerical_data(system, prec=prec, lower_limit=lower_limit, upper_limit=upper_limit, **kwargs)
    plt.plot(x, y, color=color)
    plt.xlabel('Time (s)')
    plt.ylabel('Amplitude')
    plt.title(f'Unit Step Response of ${latex(system)}$', pad=20)
    if grid:
        plt.grid()
    if show_axes:
        plt.axhline(0, color='black')
        plt.axvline(0, color='black')
    if show:
        plt.show()
        return
    return plt
def impulse_response_plot(system, color='b', prec=8, lower_limit=0, upper_limit=10, show_axes=False, grid=True, show=True, **kwargs):
    x, y = impulse_response_numerical_data(system, prec=prec, lower_limit=lower_limit, upper_limit=upper_limit, **kwargs)
    plt.plot(x, y, color=color)
    plt.xlabel('Time (s)')
    plt.ylabel('Amplitude')
    plt.title(f'Impulse Response of ${latex(system)}$', pad=20)
    if grid:
        plt.grid()
    if show_axes:
        plt.axhline(0, color='black')
        plt.axvline(0, color='black')
    if show:
        plt.show()
        return
    return plt
def ramp_response_plot(system, slope=1, color='b', prec=8, lower_limit=0, upper_limit=10, show_axes=False, grid=True, show=True, **kwargs):
    x, y = ramp_response_numerical_data(system, slope=slope, prec=prec, lower_limit=lower_limit, upper_limit=upper_limit, **kwargs)
    plt.plot(x, y, color=color)
    plt.xlabel('Time (s)')
    plt.ylabel('Amplitude')
    plt.title(f'Ramp Response of ${latex(system)}$ [Slope = {slope}]', pad=20)
    if grid:
        plt.grid()
    if show_axes:
        plt.axhline(0, color='black')
        plt.axvline(0, color='black')
    if show:
        plt.show()
        return
    return plt
def bode_magnitude_plot(system, initial_exp=-5, final_exp=5, color='b', show_axes=False, grid=True, show=True, freq_unit='rad/sec', **kwargs):
    x, y = bode_magnitude_numerical_data(system, initial_exp=initial_exp, final_exp=final_exp, freq_unit=freq_unit)
    plt.plot(x, y, color=color, **kwargs)
    plt.xscale('log')
    plt.xlabel('Frequency (%s) [Log Scale]' % freq_unit)
    plt.ylabel('Magnitude (dB)')
    plt.title(f'Bode Plot (Magnitude) of ${latex(system)}$', pad=20)
    if grid:
        plt.grid(True)
    if show_axes:
        plt.axhline(0, color='black')
        plt.axvline(0, color='black')
    if show:
        plt.show()
        return
    return plt
def bode_phase_plot(system, initial_exp=-5, final_exp=5, color='b', show_axes=False, grid=True, show=True, freq_unit='rad/sec', phase_unit='rad', phase_unwrap=True, **kwargs):
    x, y = bode_phase_numerical_data(system, initial_exp=initial_exp, final_exp=final_exp, freq_unit=freq_unit, phase_unit=phase_unit, phase_unwrap=phase_unwrap)
    plt.plot(x, y, color=color, **kwargs)
    plt.xscale('log')
    plt.xlabel('Frequency (%s) [Log Scale]' % freq_unit)
    plt.ylabel('Phase (%s)' % phase_unit)
    plt.title(f'Bode Plot (Phase) of ${latex(system)}$', pad=20)
    if grid:
        plt.grid(True)
    if show_axes:
        plt.axhline(0, color='black')
        plt.axvline(0, color='black')
    if show:
        plt.show()
        return
    return plt
def bode_plot(system, initial_exp=-5, final_exp=5, grid=True, show_axes=False, show=True, freq_unit='rad/sec', phase_unit='rad', phase_unwrap=True, **kwargs):
    plt.subplot(211)
    mag = bode_magnitude_plot(system, initial_exp=initial_exp, final_exp=final_exp, show=False, grid=grid, show_axes=show_axes, freq_unit=freq_unit, **kwargs)
    mag.title(f'Bode Plot of ${latex(system)}$', pad=20)
    mag.xlabel(None)
    plt.subplot(212)
    bode_phase_plot(system, initial_exp=initial_exp, final_exp=final_exp, show=False, grid=grid, show_axes=show_axes, freq_unit=freq_unit, phase_unit=phase_unit, phase_unwrap=phase_unwrap, **kwargs).title(None)
    if show:
        plt.show()
        return
    return plt
#: sympy.physics.quantum.circuitplot
from sympy.physics.quantum.gate import CGate as CGate
from sympy.physics.quantum.gate import CGateS as CGateS
from matplotlib.patches import Circle as Circle
from sympy.physics.quantum.gate import Gate as Gate
from matplotlib.lines import Line2D as Line2D
from sympy.core.mul import Mul as Mul
import matplotlib as matplotlib
import numpy as np
import matplotlib.pyplot as pyplot
from sympy.physics.quantum.circuitplot import render_label
class CircuitPlot:
    scale = 1.0
    fontsize = 20.0
    linewidth = 1.0
    control_radius = 0.05
    not_radius = 0.15
    swap_delta = 0.05
    labels = []
    inits = {}
    label_buffer = 0.5

    def __init__(self, c, nqubits, **kwargs):
        if not np or not matplotlib:
            raise ImportError('numpy or matplotlib not available.')
        self.circuit = c
        self.ngates = len(self.circuit.args)
        self.nqubits = nqubits
        self.update(kwargs)
        self._create_grid()
        self._create_figure()
        self._plot_wires()
        self._plot_gates()
        self._finish()

    def update(self, kwargs):
        self.__dict__.update(kwargs)

    def _create_grid(self):
        scale = self.scale
        wire_grid = np.arange(0.0, self.nqubits * scale, scale, dtype=float)
        gate_grid = np.arange(0.0, self.ngates * scale, scale, dtype=float)
        self._wire_grid = wire_grid
        self._gate_grid = gate_grid

    def _create_figure(self):
        self._figure = pyplot.figure(figsize=(self.ngates * self.scale, self.nqubits * self.scale), facecolor='w', edgecolor='w')
        ax = self._figure.add_subplot(1, 1, 1, frameon=True)
        ax.set_axis_off()
        offset = 0.5 * self.scale
        ax.set_xlim(self._gate_grid[0] - offset, self._gate_grid[-1] + offset)
        ax.set_ylim(self._wire_grid[0] - offset, self._wire_grid[-1] + offset)
        ax.set_aspect('equal')
        self._axes = ax

    def _plot_wires(self):
        xstart = self._gate_grid[0]
        xstop = self._gate_grid[-1]
        xdata = (xstart - self.scale, xstop + self.scale)
        for i in range(self.nqubits):
            ydata = (self._wire_grid[i], self._wire_grid[i])
            line = Line2D(xdata, ydata, color='k', lw=self.linewidth)
            self._axes.add_line(line)
            if self.labels:
                init_label_buffer = 0
                if self.inits.get(self.labels[i]):
                    init_label_buffer = 0.25
                self._axes.text(xdata[0] - self.label_buffer - init_label_buffer, ydata[0], render_label(self.labels[i], self.inits), size=self.fontsize, color='k', ha='center', va='center')
        self._plot_measured_wires()

    def _plot_measured_wires(self):
        ismeasured = self._measurements()
        xstop = self._gate_grid[-1]
        dy = 0.04
        for im in ismeasured:
            xdata = (self._gate_grid[ismeasured[im]], xstop + self.scale)
            ydata = (self._wire_grid[im] + dy, self._wire_grid[im] + dy)
            line = Line2D(xdata, ydata, color='k', lw=self.linewidth)
            self._axes.add_line(line)
        for i, g in enumerate(self._gates()):
            if isinstance(g, (CGate, CGateS)):
                wires = g.controls + g.targets
                for wire in wires:
                    if wire in ismeasured and self._gate_grid[i] > self._gate_grid[ismeasured[wire]]:
                        ydata = (min(wires), max(wires))
                        xdata = (self._gate_grid[i] - dy, self._gate_grid[i] - dy)
                        line = Line2D(xdata, ydata, color='k', lw=self.linewidth)
                        self._axes.add_line(line)

    def _gates(self):
        gates = []
        if isinstance(self.circuit, Mul):
            for g in reversed(self.circuit.args):
                if isinstance(g, Gate):
                    gates.append(g)
        elif isinstance(self.circuit, Gate):
            gates.append(self.circuit)
        return gates

    def _plot_gates(self):
        for i, gate in enumerate(self._gates()):
            gate.plot_gate(self, i)

    def _measurements(self):
        ismeasured = {}
        for i, g in enumerate(self._gates()):
            if getattr(g, 'measurement', False):
                for target in g.targets:
                    if target in ismeasured:
                        if ismeasured[target] > i:
                            ismeasured[target] = i
                    else:
                        ismeasured[target] = i
        return ismeasured

    def _finish(self):
        for o in self._figure.findobj():
            o.set_clip_on(False)

    def one_qubit_box(self, t, gate_idx, wire_idx):
        x = self._gate_grid[gate_idx]
        y = self._wire_grid[wire_idx]
        self._axes.text(x, y, t, color='k', ha='center', va='center', bbox={'ec': 'k', 'fc': 'w', 'fill': True, 'lw': self.linewidth}, size=self.fontsize)

    def two_qubit_box(self, t, gate_idx, wire_idx):
        print(self._gate_grid)
        print(self._wire_grid)

    def control_line(self, gate_idx, min_wire, max_wire):
        xdata = (self._gate_grid[gate_idx], self._gate_grid[gate_idx])
        ydata = (self._wire_grid[min_wire], self._wire_grid[max_wire])
        line = Line2D(xdata, ydata, color='k', lw=self.linewidth)
        self._axes.add_line(line)

    def control_point(self, gate_idx, wire_idx):
        x = self._gate_grid[gate_idx]
        y = self._wire_grid[wire_idx]
        radius = self.control_radius
        c = Circle((x, y), radius * self.scale, ec='k', fc='k', fill=True, lw=self.linewidth)
        self._axes.add_patch(c)

    def not_point(self, gate_idx, wire_idx):
        x = self._gate_grid[gate_idx]
        y = self._wire_grid[wire_idx]
        radius = self.not_radius
        c = Circle((x, y), radius, ec='k', fc='w', fill=False, lw=self.linewidth)
        self._axes.add_patch(c)
        l = Line2D((x, x), (y - radius, y + radius), color='k', lw=self.linewidth)
        self._axes.add_line(l)

    def swap_point(self, gate_idx, wire_idx):
        x = self._gate_grid[gate_idx]
        y = self._wire_grid[wire_idx]
        d = self.swap_delta
        l1 = Line2D((x - d, x + d), (y - d, y + d), color='k', lw=self.linewidth)
        l2 = Line2D((x - d, x + d), (y + d, y - d), color='k', lw=self.linewidth)
        self._axes.add_line(l1)
        self._axes.add_line(l2)
def circuit_plot(c, nqubits, **kwargs):
    return CircuitPlot(c, nqubits, **kwargs)
#: sympy.physics.quantum.gate
from sympy.physics.quantum.gate import OneQubitGate
from itertools import chain as chain
from sympy.core.sorting import default_sort_key as default_sort_key
def _max(*args, **kwargs):
    if 'key' not in kwargs:
        kwargs['key'] = default_sort_key
    return max(*args, **kwargs)
def _min(*args, **kwargs):
    if 'key' not in kwargs:
        kwargs['key'] = default_sort_key
    return min(*args, **kwargs)
def CGate__plot_gate(self, circ_plot, gate_idx):
    min_wire = int(_min(chain(self.controls, self.targets)))
    max_wire = int(_max(chain(self.controls, self.targets)))
    circ_plot.control_line(gate_idx, min_wire, max_wire)
    for c in self.controls:
        circ_plot.control_point(gate_idx, int(c))
    if self.simplify_cgate:
        if self.gate.gate_name == 'X':
            self.gate.plot_gate_plus(circ_plot, gate_idx)
        elif self.gate.gate_name == 'Z':
            circ_plot.control_point(gate_idx, self.targets[0])
        else:
            self.gate.plot_gate(circ_plot, gate_idx)
    else:
        self.gate.plot_gate(circ_plot, gate_idx)
def UGate__plot_gate(self, circ_plot, gate_idx):
    circ_plot.one_qubit_box(self.gate_name_plot, gate_idx, int(self.targets[0]))
def OneQubitGate__plot_gate(self, circ_plot, gate_idx):
    circ_plot.one_qubit_box(self.gate_name_plot, gate_idx, int(self.targets[0]))
def XGate__plot_gate(self, circ_plot, gate_idx):
    OneQubitGate.plot_gate(self, circ_plot, gate_idx)
def XGate__plot_gate_plus(self, circ_plot, gate_idx):
    circ_plot.not_point(gate_idx, int(self.label[0]))
def SwapGate__plot_gate(self, circ_plot, gate_idx):
    min_wire = int(_min(self.targets))
    max_wire = int(_max(self.targets))
    circ_plot.control_line(gate_idx, min_wire, max_wire)
    circ_plot.swap_point(gate_idx, min_wire)
    circ_plot.swap_point(gate_idx, max_wire)
#: sympy.plotting.backends.matplotlibbackend.matplotlib
from sympy.core.basic import Basic as Basic
from collections.abc import Callable as Callable
import sympy.plotting.backends.base_backend as base_backend
from sympy.external.importtools import import_module as import_module
from sympy.printing.latex import latex
def _str_or_latex(label):
    if isinstance(label, Basic):
        return latex(label, mode='inline')
    return str(label)
def _matplotlib_list(interval_list):
    xlist = []
    ylist = []
    if len(interval_list):
        for intervals in interval_list:
            intervalx = intervals[0]
            intervaly = intervals[1]
            xlist.extend([intervalx.start, intervalx.start, intervalx.end, intervalx.end, None])
            ylist.extend([intervaly.start, intervaly.end, intervaly.end, intervaly.start, None])
    else:
        xlist.extend((None, None, None, None))
        ylist.extend((None, None, None, None))
    return (xlist, ylist)
def MatplotlibBackend____init__(self, *series, **kwargs):
    self.matplotlib = import_module('matplotlib', import_kwargs={'fromlist': ['pyplot', 'cm', 'collections']}, min_module_version='1.1.0', catch=(RuntimeError,))
    self.plt = self.matplotlib.pyplot
    self.cm = self.matplotlib.cm
    self.LineCollection = self.matplotlib.collections.LineCollection
    self.aspect = kwargs.get('aspect_ratio', 'auto')
    if self.aspect != 'auto':
        self.aspect = float(self.aspect[1]) / self.aspect[0]
    self._plotgrid_fig = kwargs.pop('fig', None)
    self._plotgrid_ax = kwargs.pop('ax', None)
def MatplotlibBackend___create_figure(self):

    def set_spines(ax):
        ax.spines['left'].set_position('zero')
        ax.spines['right'].set_color('none')
        ax.spines['bottom'].set_position('zero')
        ax.spines['top'].set_color('none')
        ax.xaxis.set_ticks_position('bottom')
        ax.yaxis.set_ticks_position('left')
    if self._plotgrid_fig is not None:
        self.fig = self._plotgrid_fig
        self.ax = self._plotgrid_ax
        if not any((s.is_3D for s in self._series)):
            set_spines(self.ax)
    else:
        self.fig = self.plt.figure(figsize=self.size)
        if any((s.is_3D for s in self._series)):
            self.ax = self.fig.add_subplot(1, 1, 1, projection='3d')
        else:
            self.ax = self.fig.add_subplot(1, 1, 1)
            set_spines(self.ax)
def MatplotlibBackend__static__get_segments(x, y, z=None):
    np = import_module('numpy')
    if z is not None:
        dim = 3
        points = (x, y, z)
    else:
        dim = 2
        points = (x, y)
    points = np.ma.array(points).T.reshape(-1, 1, dim)
    return np.ma.concatenate([points[:-1], points[1:]], axis=1)
def MatplotlibBackend___process_series(self, series, ax):
    np = import_module('numpy')
    mpl_toolkits = import_module('mpl_toolkits', import_kwargs={'fromlist': ['mplot3d']})
    xlims, ylims, zlims = ([], [], [])
    for s in series:
        if s.is_2Dline:
            if s.is_parametric:
                x, y, param = s.get_data()
            else:
                x, y = s.get_data()
            if isinstance(s.line_color, (int, float)) or callable(s.line_color):
                segments = self.get_segments(x, y)
                collection = self.LineCollection(segments)
                collection.set_array(s.get_color_array())
                ax.add_collection(collection)
            else:
                lbl = _str_or_latex(s.label)
                line, = ax.plot(x, y, label=lbl, color=s.line_color)
        elif s.is_contour:
            ax.contour(*s.get_data())
        elif s.is_3Dline:
            x, y, z, param = s.get_data()
            if isinstance(s.line_color, (int, float)) or callable(s.line_color):
                art3d = mpl_toolkits.mplot3d.art3d
                segments = self.get_segments(x, y, z)
                collection = art3d.Line3DCollection(segments)
                collection.set_array(s.get_color_array())
                ax.add_collection(collection)
            else:
                lbl = _str_or_latex(s.label)
                ax.plot(x, y, z, label=lbl, color=s.line_color)
            xlims.append(s._xlim)
            ylims.append(s._ylim)
            zlims.append(s._zlim)
        elif s.is_3Dsurface:
            if s.is_parametric:
                x, y, z, u, v = s.get_data()
            else:
                x, y, z = s.get_data()
            collection = ax.plot_surface(x, y, z, cmap=getattr(self.cm, 'viridis', self.cm.jet), rstride=1, cstride=1, linewidth=0.1)
            if isinstance(s.surface_color, (float, int, Callable)):
                color_array = s.get_color_array()
                color_array = color_array.reshape(color_array.size)
                collection.set_array(color_array)
            else:
                collection.set_color(s.surface_color)
            xlims.append(s._xlim)
            ylims.append(s._ylim)
            zlims.append(s._zlim)
        elif s.is_implicit:
            points = s.get_data()
            if len(points) == 2:
                x, y = _matplotlib_list(points[0])
                ax.fill(x, y, facecolor=s.line_color, edgecolor='None')
            else:
                ListedColormap = self.matplotlib.colors.ListedColormap
                colormap = ListedColormap(['white', s.line_color])
                xarray, yarray, zarray, plot_type = points
                if plot_type == 'contour':
                    ax.contour(xarray, yarray, zarray, cmap=colormap)
                else:
                    ax.contourf(xarray, yarray, zarray, cmap=colormap)
        elif s.is_generic:
            if s.type == 'markers':
                ax.plot(*s.args, **s.rendering_kw)
            elif s.type == 'annotations':
                ax.annotate(*s.args, **s.rendering_kw)
            elif s.type == 'fill':
                ax.fill_between(*s.args, **s.rendering_kw)
            elif s.type == 'rectangles':
                ax.add_patch(self.matplotlib.patches.Rectangle(*s.args, **s.rendering_kw))
        else:
            raise NotImplementedError('{} is not supported in the SymPy plotting module with matplotlib backend. Please report this issue.'.format(ax))
    Axes3D = mpl_toolkits.mplot3d.Axes3D
    if not isinstance(ax, Axes3D):
        ax.autoscale_view(scalex=ax.get_autoscalex_on(), scaley=ax.get_autoscaley_on())
    else:
        if xlims:
            xlims = np.array(xlims)
            xlim = (np.amin(xlims[:, 0]), np.amax(xlims[:, 1]))
            ax.set_xlim(xlim)
        else:
            ax.set_xlim([0, 1])
        if ylims:
            ylims = np.array(ylims)
            ylim = (np.amin(ylims[:, 0]), np.amax(ylims[:, 1]))
            ax.set_ylim(ylim)
        else:
            ax.set_ylim([0, 1])
        if zlims:
            zlims = np.array(zlims)
            zlim = (np.amin(zlims[:, 0]), np.amax(zlims[:, 1]))
            ax.set_zlim(zlim)
        else:
            ax.set_zlim([0, 1])
    if self.xscale and (not isinstance(ax, Axes3D)):
        ax.set_xscale(self.xscale)
    if self.yscale and (not isinstance(ax, Axes3D)):
        ax.set_yscale(self.yscale)
    if not isinstance(ax, Axes3D) or self.matplotlib.__version__ >= '1.2.0':
        ax.set_autoscale_on(self.autoscale)
    if self.axis_center:
        val = self.axis_center
        if isinstance(ax, Axes3D):
            pass
        elif val == 'center':
            ax.spines['left'].set_position('center')
            ax.spines['bottom'].set_position('center')
        elif val == 'auto':
            xl, xh = ax.get_xlim()
            yl, yh = ax.get_ylim()
            pos_left = ('data', 0) if xl * xh <= 0 else 'center'
            pos_bottom = ('data', 0) if yl * yh <= 0 else 'center'
            ax.spines['left'].set_position(pos_left)
            ax.spines['bottom'].set_position(pos_bottom)
        else:
            ax.spines['left'].set_position(('data', val[0]))
            ax.spines['bottom'].set_position(('data', val[1]))
    if not self.axis:
        ax.set_axis_off()
    if self.legend:
        if ax.legend():
            ax.legend_.set_visible(self.legend)
    if self.margin:
        ax.set_xmargin(self.margin)
        ax.set_ymargin(self.margin)
    if self.title:
        ax.set_title(self.title)
    if self.xlabel:
        xlbl = _str_or_latex(self.xlabel)
        ax.set_xlabel(xlbl, position=(1, 0))
    if self.ylabel:
        ylbl = _str_or_latex(self.ylabel)
        ax.set_ylabel(ylbl, position=(0, 1))
    if isinstance(ax, Axes3D) and self.zlabel:
        zlbl = _str_or_latex(self.zlabel)
        ax.set_zlabel(zlbl, position=(0, 1))
    if self.xlim:
        ax.set_xlim(self.xlim)
    if self.ylim:
        ax.set_ylim(self.ylim)
    self.ax.set_aspect(self.aspect)
def MatplotlibBackend__process_series(self):
    self._create_figure()
    self._process_series(self._series, self.ax)
def MatplotlibBackend__show(self):
    self.process_series()
    if base_backend._show:
        self.fig.tight_layout()
        self.plt.show()
    else:
        self.close()
def MatplotlibBackend__save(self, path):
    self.process_series()
    self.fig.savefig(path)
def MatplotlibBackend__close(self):
    self.plt.close(self.fig)
#: sympy.plotting.plotgrid
import sympy.plotting.backends.base_backend as base_backend
def PlotGrid___create_figure(self):
    gs = self.matplotlib.gridspec.GridSpec(self.nrows, self.ncolumns)
    mapping = {}
    c = 0
    for i in range(self.nrows):
        for j in range(self.ncolumns):
            if c < len(self.args):
                mapping[gs[i, j]] = self.args[c]
            c += 1
    kw = {} if not self.size else {'figsize': self.size}
    self._fig = self.matplotlib.pyplot.figure(**kw)
    for spec, p in mapping.items():
        kw = {'projection': '3d'} if len(p._series) > 0 and p._series[0].is_3D else {}
        cur_ax = self._fig.add_subplot(spec, **kw)
        p._plotgrid_fig = self._fig
        p._plotgrid_ax = cur_ax
        p.process_series()
def PlotGrid__close(self):
    self.matplotlib.pyplot.close(self.fig)
def PlotGrid__show(self):
    if base_backend._show:
        self.fig.tight_layout()
        self.matplotlib.pyplot.show()
    else:
        self.close()
def PlotGrid__save(self, path):
    self.fig.savefig(path)
