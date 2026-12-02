# A 74-point no-three-in-line configuration in the 7 × 7 × 7 grid

This repository records 74 lattice points in `{0,1,…,6}³` such that no three
distinct points are collinear in real space. Thus **a(7) ≥ 74** for
[OEIS A399138](https://oeis.org/A399138). This is a lower-bound certificate;
it does not determine the maximum or assert an upper bound.

- [Coordinates](witness74.txt), one point per line
- [Lean proof](NoThreeInLine7.lean)
- [Lean verification log](verification.txt)

The set is invariant under swapping its first two coordinates. It consists
of 32 reflected pairs and 10 points on the plane `x = y`. The final point
added during construction was `(1, 1, 3)`.

## Reproduce the checks

For an independent integer-coordinate check, run `python3 verify.py`. It
checks coordinate equality with the Lean witness, distinctness, grid bounds,
the stated reflection symmetry, and all 64,824 unordered triples by integer
cross products.

For the Lean check, install [elan](https://github.com/leanprover/elan) and run
the following from this directory:

```sh
lake update
lake exe cache get
lake env lean -j1 NoThreeInLine7.lean
```

Lean 4.19.0 and the mathlib revision are pinned. The kernel verifies
`Grid7.B74Wb595c5553b38aa5ab80dLite.exists_74`: the list has length 74,
has no duplicates, lies within the grid, and has no collinear triple
of distinct points. The proof defines collinearity using the three integer
minors, which vanish exactly when the real cross product vanishes.

## Prior work and provenance

The earlier 73-point witness is recorded in [OEIS A399138](https://oeis.org/A399138)
and in Aleksei Kudriashov's [Certified computations on no-three-in-line problems](https://arxiv.org/abs/2609.25133).
OpenAI tools assisted with the search, formalization, verification, and
documentation. The included log records kernel verification; it does not
assert independent human review.
