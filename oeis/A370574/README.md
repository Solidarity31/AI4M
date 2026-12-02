# A370574: independent Lean verification

For a positive integer $n$, let $a(n)$ be the least positive integer $k$
for which $n^2\oplus k^2$ is a positive square, or $-1$ if there is no
such $k$. Here $\oplus$ denotes bitwise XOR.

**Theorem.** For positive integers $n$, we have $a(n)>0$ if and only if
$n>2$.

This directory records an independent Lean verification of the existence
result for [OEIS A370574](https://oeis.org/A370574). The conjecture for
$n>2$ was previously formalized by
[@etgbrown in Left to Solve PR #48626](https://github.com/lefttosolve2/open-math-agents/pull/48626),
merged on November 29, 2026. No priority claim is made here.

## Proof

We use the known existence result for [A224515](https://oeis.org/A224515):
for every positive odd integer $u$, there is a nonnegative integer $j$
such that $u^2=j^2\oplus(j+1)^2$. If $u>1$, then $j\ne0$. Cancelling
$j^2$ gives $u^2\oplus j^2=(j+1)^2$, so $u$ has a positive square partner.

If $n^2\oplus k^2=m^2$, the same identity holds after multiplying $n,k,m$
by $2^t$ for any $t\ge0$: each square is shifted left by $2t$ binary
places, and XOR commutes with that shift. Write $n=2^t u$ with $u$ odd.
If $u>1$, scale the partner for $u$. If $u=1$ and $n>2$, then $n$ is a
power of two at least $4$; scale the identity $4^2\oplus3^2=5^2$.
This covers all $n>2$.

For $n=1$ or $2$, XOR with $n^2$ changes a number by $\pm1$ or $\pm4$,
respectively, since $n^2$ is a power of two. No two positive squares
differ by $1$ or $4$: the gap from $1$ to the next square is $3$, the
gap from $1$ to any later square is at least $8$, and all consecutive
gaps starting at $2^2$ or higher are at least $5$.

This argument produces a partner. It does not assert that the partner
so obtained is the least one.

## Lean verification

The Lean file contains its own proof of the consecutive-square
existence result. The main statements are:

- **A370574.conjecture**: for each natural number $n>2$, there are positive
  integers $k,m$ with $n^2\oplus k^2=m^2$.
- **A370574.hasPartner_iff**: for each positive natural number $n$,
  such $k,m$ exist exactly when $n>2$.

Use [elan](https://github.com/leanprover/elan) and run these commands
from this directory:

    lake update
    lake exe cache get
    lake env lean -j 1 -M 2048 A370574.lean

Lean 4.34.0-rc2 and the mathlib revision are pinned in the project
files. See [verification.txt](verification.txt) for the recorded check.

## Prior work and provenance

The consecutive-square existence result is recorded in
[Tsoukalas et al. (2026)](https://arxiv.org/abs/2605.22763v1) with an
[associated Lean proof](https://github.com/google-deepmind/alphaproof-nexus-results/blob/main/APNOutputs/OEIS/A224515_conjecture_existence.lean).
The proof here uses that existence result to recover A370574. It also
checks the two exceptional inputs $n=1,2$.

For results on XORs of squares with a fixed gap, see
[Shifted squares under XOR](../../shifted-squares-xor/README.md).

OpenAI tools assisted with the derivation, the Lean formalization and
the write-up. The Lean source was checked by the kernel. This record
does not claim an independent human review.
