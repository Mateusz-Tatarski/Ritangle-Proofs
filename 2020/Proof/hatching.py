"""Black line patterns for the two 2020 papers."""

from math import ceil


def hatch(canvas, outline, angle, spacing):
    """Clip parallel lines to a closed region, keeping the diagram vector-based."""
    # Every figure fits within 500 points of its local origin, including rotations.
    extent = 500
    count = ceil(extent / spacing)
    canvas.saveState()
    canvas.clipPath(outline, stroke=0, fill=0)
    canvas.rotate(angle)
    canvas.setStrokeGray(0)
    canvas.setLineWidth(0.28)
    canvas.lines([(-extent, i * spacing, extent, i * spacing)
                  for i in range(-count, count + 1)])
    canvas.restoreState()
