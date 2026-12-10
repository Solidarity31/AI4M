# No three in a line in the 7 × 7 × 7 grid

Let a(7) be the largest size of a subset of `{0, …, 6}³` with no three collinear points. See [OEIS A399138](https://oeis.org/A399138).

- **Lower bound: a(7) ≥ 74.** [Nishida](https://arxiv.org/abs/2612.00585) published a 74-point configuration. Our [Lean-verified witness](../grid7-74/README.md) is equivalent to it under a symmetry of the cube.
- **Upper bound: a(7) ≤ 89.** Lean verifies this bound for all configurations, with no symmetry assumption. This improves on [Kudriashov and the Athanor lab’s upper bound of 90](https://github.com/iwasborninbali/oeis-A399138/blob/main/README.md).
- **Computational upper bound: a(7) ≤ 88.** An exact integer computation excludes 89-point configurations. The full Lean formalization of this stronger bound is in progress.

- **Computer-assisted upper bound: a(7) ≤ 87.** A complete integer computation excludes 88-point configurations. See the [proof outline and verification summary](upper-bound/upper87/README.md). This bound has not been fully formalized in Lean.

The bounds are **74 ≤ a(7) ≤ 87**. The exact value remains open.
