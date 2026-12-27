"""Stage 07. Regenerate the conservative input of the weighted-packing proof."""

import csv
from pathlib import Path

import area
import density
import directions
from check_estimates import ordinary_endpoints
from union import uncovered

if not __debug__:
    raise RuntimeError("Assertions required")


def residual():
    # The proof allows discarding the entire last band. Preserve the original
    # superset there so that the independently archived next stage still fits.
    for L in range(200, 350, 5):
        cuts = []
        if L == 250:
            for a, b in [(707, 717), (760, 770), (825, 835)]:
                cuts.extend((L, L + 5, a, b, x, y) for x, y in density.CUTS)
            cuts.append((250, 255, 707, 712, 5700, 5710))
        if L == 345:
            cuts = [
                (L, L + 5, a, b, x, y)
                for a, b, x, y in [
                    (707, 790, 3535, 14000),
                    (790, 793, 3535, 4151),
                    (790, 793, 4459, 5075),
                    (790, 793, 7000, 8000),
                    (793, 820, 3535, 14000),
                    (820, 823, 4459, 5075),
                    (823, 825, 4151, 14000),
                    (825, 1000, 3535, 14000),
                ]
            ]
        for z in uncovered(cuts, 707, 1000, area.ranges(L, L + 5)):
            yield (L, L + 5, *z)


def audit(rows):
    # Rebuild every allowed unit-band bin independently of the union sweep.
    # It suffices to cover 200 <= R < 345. The last band is entirely redundant.
    for L in range(200, 345, 5):
        bins = {
            r
            for i in range(L + 1, L + 6)
            for x, y in area.left.__wrapped__(i)
            for r in range(x, y)
        }
        if L == 250:
            for x, y in [*density.CUTS, (5700, 5710)]:
                bins.difference_update(range(x, y))
        here = [r for r in rows if r[0] == L]
        ends = sorted({707, 1000} | {s for z in here for s in z[2:4]})
        for s, S in zip(ends, ends[1:]):
            covered = {
                r for _, _, x, y, a, b in here if x <= s < S <= y for r in range(a, b)
            }
            assert bins <= covered, (L, s, min(bins - covered))
    print("PASS independent sweep for 200 <= R < 345")


def main():
    area.constants()
    ordinary_endpoints()
    assert max(y for x, y in area.ranges(345, 460)) <= 11500
    print("PASS ordinary area bound above R = 345")
    density.check()
    directions.check()
    out = list(residual())
    assert len(out) == 1303 and max(q[5] for q in out) == 9227
    audit(out)
    with Path("remaining.csv").open("w", newline="") as f:
        csv.writer(f).writerows(
            [("R_lo", "R_hi", "1000s_lo", "1000s_hi", "1000r_lo", "1000r_hi"), *out]
        )
    print("PASS analytic stage 07: 200 < R < 345, 1303 conservative rectangles")


if __name__ == "__main__":
    main()
