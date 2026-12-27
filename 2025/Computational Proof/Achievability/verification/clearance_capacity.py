"""Upper counts for discs of arbitrary phase, proved with integer centre boxes."""
from functools import lru_cache
import numpy as np


@lru_cache(maxsize=None)
def threshold_numerators(radius=48, divisions=96):
    """Entry j-1 over divisions**2 is a lower bound on radius^2 for j points."""
    assert divisions % 2 == 0 and 0 < radius < 1000 and 2 <= divisions <= 512
    # Translate/reflect the centre into [0,1/2]^2. Integer grid points outside
    # these coordinate limits cannot meet any disc in the requested range.
    points = np.arange(-radius, radius + 2, dtype=np.int64) * divisions
    intervals = np.arange(divisions // 2, dtype=np.int64)[:, None]
    distances = np.maximum(np.maximum(intervals - points, points - intervals - 1), 0)**2
    upper = (radius * divisions)**2
    best = np.full(len(points)**2, upper + 1, dtype=np.int64)
    for i, xd in enumerate(distances):
        for yd in distances[:i + 1]:  # Swapping the coordinates preserves the grid.
            values = np.sort((xd[:, None] + yd).ravel())
            best = np.minimum(best, values)
    cut = np.searchsorted(best, upper, side='right')
    return tuple(map(int, best[:cut]))
