"""Check the actual submitted text against all the rules using integer arithmetic."""

from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent.parent
LEAN = HERE.parent / "Lean" / "Ritangle2023"
TEAMS = "ABCDEFGHIJKL"
ROUNDS = (1, 2, 3)

# Original example, transcribed by round and then board. Each pair is White first.
EXAMPLE = (
    "DC AB FE  CB FA ED  EA CF BD  DA FB CE",
    "EA CF BD  AE BD FC  FD BE AC  DC EF AB",
    "BE DF CA  AC EB DF  FB DA CE  AF ED BC",
)


def parse(line):
    match = re.fullmatch(r"([123]),([A-L])\.([0-9]{2}),([A-L])\.([0-9]{2})", line)
    assert match, f"Invalid game format {line!r}"
    r, a, i, b, j = match.groups()
    return int(r), (a, int(i)), (b, int(j))


def check(n, boards, games):
    teams, ranks = TEAMS[:n], range(1, boards + 1)
    players = set(product(teams, ranks))
    played, opponents, meetings = set(), defaultdict(set), Counter()
    white, per_round, weighted = Counter(), Counter(), Counter()
    floats, up, down = Counter(), Counter(), Counter()
    codes = {}
    for r, w, b in games:
        assert r in ROUNDS and w in players and b in players and w[0] != b[0], (r, w, b)
        for p, q in ((w, b), (b, w)):
            assert (r, p) not in played, (r, p)
            played.add((r, p))
            assert q[0] not in opponents[p], (p, q[0])
            opponents[p].add(q[0])
            codes[r, p] = 1000 * (p == w) + 10 * TEAMS.index(q[0]) + q[1] - 1
        meetings[tuple(sorted((w[0], b[0])))] += 1
        white[w] += 1
        per_round[w[0], r] += 1
        weighted[w[0]] += w[1]
        if w[1] != b[1]:
            assert w[1] == b[1] + 1, (r, w, b)
            up[w] += 1
            down[b] += 1
            floats[r, w[1]] += 1
            floats[r, b[1]] += 1
    assert played == set(product(ROUNDS, players))
    lo, rem = divmod(3 * boards, n - 1)
    assert all(lo <= meetings[p] <= lo + bool(rem) for p in combinations(teams, 2))
    assert all(x <= 1 for x in floats.values())
    assert all(up[p] <= 1 and down[p] <= 1 and white[p] in (1, 2) for p in players)
    assert all(sum(per_round[t, r] for r in ROUNDS) == 3 * boards // 2 for t in teams)

    # Compare both sides of each game directly with the Lean witness table.
    source = (LEAN / "Witnesses.lean").read_text(encoding="utf-8")
    table = source.split(f": Schedule {n} {boards} := decode")[1].split("\n\n")[0]
    assert literal_eval(table.strip()) == [
        [[codes[r, (t, b)] for b in ranks] for t in teams] for r in ROUNDS
    ]
    x = sum(abs(2 * per_round[t, r] - boards) for t, r in product(teams, ROUNDS))
    y = sum(abs(sum(up[t, b] - down[t, b] for b in ranks)) for t in teams)
    z = sum(abs(1 - Fraction(4 * weighted[t], 3 * boards * (boards + 1))) for t in teams)
    print(f"{n:2} teams, {len(played)//2:3} games   X={x}  Y={y}  Z={z}  Q={x+y+z}")
    print("   W in team order:", *(weighted[t] for t in teams))
    return x + y + z


def display(q):
    # Scores are nonnegative. Round only once, after multiplying by 100.
    cents = int(100 * q + Fraction(1, 2))
    return f"{cents // 100}.{cents % 100:02}"


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    # Compare with the supplied 2023 problem without requiring another copy.
    statement = (LEAN / "Problem.lean").read_bytes()
    assert sha256(statement).hexdigest() == "73f628ea79d1af0d7ae5b124f19e80395e2b94d8bebaa3ceb465f898ab4cfe60"
    lines = (HERE / "Submission.txt").read_text(encoding="ascii").splitlines()
    assert len(lines) == 349
    sample = check(6, 4, ((r, (w, k // 3 + 1), (b, k // 3 + 1))
                          for r, row in enumerate(EXAMPLE, 1)
                          for k, (w, b) in enumerate(row.split())))
    q11 = check(11, 10, map(parse, lines[3:168]))
    q12 = check(12, 10, map(parse, lines[169:]))
    assert (sample, q11, q12) == (Fraction(304, 15), Fraction(15, 165), Fraction(12, 165))
    scores = [display(x) for x in (sample, q11 + q12, q11, q12)]
    assert [*lines[:3], lines[168]] == scores
    print(f"Combined score {q11 + q12}. All checks passed. Scores:", *scores)


if __name__ == "__main__":
    main()
