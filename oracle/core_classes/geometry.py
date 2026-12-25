"""The classes of sympy.geometry that rsympy models (see oracle/gen_core_tables.py)."""

from sympy.geometry import curve
from sympy.geometry import ellipse
from sympy.geometry import entity
from sympy.geometry import line
from sympy.geometry import parabola
from sympy.geometry import plane
from sympy.geometry import point
from sympy.geometry import polygon

CLASSES = [
    ("GeometryEntity", entity.GeometryEntity),
    ("Curve", curve.Curve),
    ("Ellipse", ellipse.Ellipse),
    ("Circle", ellipse.Circle),
    ("Line", line.Line),
    ("Ray", line.Ray),
    ("Segment", line.Segment),
    ("Line2D", line.Line2D),
    ("Ray2D", line.Ray2D),
    ("Segment2D", line.Segment2D),
    ("Line3D", line.Line3D),
    ("Ray3D", line.Ray3D),
    ("Segment3D", line.Segment3D),
    ("Parabola", parabola.Parabola),
    ("Plane", plane.Plane),
    ("Point", point.Point),
    ("Point2D", point.Point2D),
    ("Point3D", point.Point3D),
    ("Polygon", polygon.Polygon),
    ("RegularPolygon", polygon.RegularPolygon),
    ("Triangle", polygon.Triangle),
]

TAGS = [
    ("GeometryEntity", entity.GeometryEntity),
    ("GeometrySet", entity.GeometrySet),
    ("LinearEntity", line.LinearEntity),
    ("LinearEntity2D", line.LinearEntity2D),
    ("LinearEntity3D", line.LinearEntity3D),
    ("Line", line.Line),
    ("Ray", line.Ray),
    ("Segment", line.Segment),
    ("Polygon", polygon.Polygon),
    ("Ellipse", ellipse.Ellipse),
    ("Point", point.Point),
]
