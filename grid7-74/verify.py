from itertools import combinations
from pathlib import Path
import re

base = Path(__file__).resolve().parent
points = [tuple(map(int, row.split())) for row in (base / "witness74.txt").read_text().splitlines()]
if len(points) != 74 or len(set(points)) != 74:
    raise ValueError("Expected exactly 74 distinct points")
if any(len(p) != 3 or not all(0 <= c <= 6 for c in p) for p in points):
    raise ValueError("A point lies outside the grid")
source = (base / "NoThreeInLine7.lean").read_text()
literal = re.search(r"def points : List Point := \[(.*?)\]", source, re.S)
if literal is None:
    raise ValueError("Lean witness not found")
lean_points = [tuple(map(int, p)) for p in re.findall(r"\((\d+), (\d+), (\d+)\)", literal[1])]
if lean_points != points:
    raise ValueError("Coordinate file does not match Lean")
point_set = set(points)
if {(y, x, z) for x, y, z in points} != point_set:
    raise ValueError("Reflection symmetry failed")
count = 0
for a, b, c in combinations(points, 3):
    u = [x - y for x, y in zip(b, a)]
    v = [x - y for x, y in zip(c, a)]
    if all(u[i] * v[j] == u[j] * v[i] for i, j in combinations(range(3), 2)):
        raise ValueError(f"Collinear triple: {a}, {b}, {c}")
    count += 1
print(f"{len(points)} points, {count:,} triples, no collinear triple; axis-swap symmetry verified.")
