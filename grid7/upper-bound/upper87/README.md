# A computer-assisted upper bound of 87

Let `a(7)` be the maximum number of points in `{0, …, 6}³` with no three collinear. We exclude every 88-point set with this property. Since taking a subset preserves the property, this proves **a(7) ≤ 87** without assuming any symmetry of the point set.

Combined with [Nishida’s 74-point construction](https://arxiv.org/abs/2612.00585), this gives **74 ≤ a(7) ≤ 87**. We do not claim a construction of size 87 or an exact maximum. The [Lean upper bound of 89](../grid7-upper89-lean.zip) is a separate result.

## Proof outline

A coordinate slice contains at most 14 points: it is the union of seven parallel grid lines, each containing at most two selected points. We partition the putative 88-point sets as follows.

| Case | Coverage |
| --- | --- |
| Some coordinate slice contains 14 points | Two or more axes with such a slice: 4,426 roots. Exactly one such axis: 8,244,456 addresses in 858 blocks. |
| All coordinate slices contain at most 13 points; on each axis, three 13-point slices occur at heights in arithmetic progression | All 1,142,808 legal anchor triples at all nine possible height triples, giving 10,285,272 branches. |
| All coordinate slices contain at most 13 points; at least one axis has no such arithmetic progression | 5,862 rank–height cells and 182,097,168 addresses, covered by 58 accepted batches. |

For the last two cases, the seven slice sizes along an axis have total deficit 3 from the per-slice cap of 13. Of the 84 ordered deficit profiles, 74 put three 13-point slices at heights in arithmetic progression and 10 do not. In the last case we can move an axis of the latter kind to the z-axis and use reflection and in-plane symmetries to normalize the anchor slices. This uses equivalences of the ambient cube, not symmetry assumptions on the configuration. The search applies integer collinearity tests and safe capacity bounds. Any unclosed branch would prevent the upper-bound claim; all three cases closed.

## Verification scope

The [verification summary](verification-summary.json) records counts from the final computational run. This is a computer-assisted proof, **not a Lean theorem**. In a fresh [archive check](archive-check.json), the merge checker validated the ledger and all four source volumes, including 61 nested archives and 174 links from batch descriptors to archived members. It does not rerun the geometry. Parts of the secondary geometry checks share code; the separate Python cross-check of the single-axis 14-point case samples 3,329 addresses, rather than repeating that entire enumeration independently. All 698 terminal cases in that branch were separately replayed.

The original archives are inventoried by name and size in `verification-summary.json`. The [SHA-256 list](SHA256SUMS.txt) identifies the original private archive bytes; it does not assert that those archives have been published or that future sanitized assets will have the same hashes. The full geometry replay uses the source and instructions in the original volumes, not this summary alone.

Related entries: [OEIS A399138](https://oeis.org/A399138) and [Kudriashov / Athanor’s earlier upper bound of 90](https://github.com/iwasborninbali/oeis-A399138/blob/main/README.md).
