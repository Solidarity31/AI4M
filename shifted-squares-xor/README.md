# Shifted squares under XOR

For integers $d\ge 1$ and $k\ge 0$, set
$
T_d(k)=k^2\oplus(k+d)^2,
$
where $\oplus$ denotes bitwise XOR.

The map $T_d$ is injective exactly when $d$ is odd. For each odd
gap, a finite 2-adic lift and a divisibility check decide whether an
integer belongs to the image and recover its unique preimage. Even gaps
have explicit collisions with arbitrarily large inputs. For example,
$T_3(1)=17$, but $21$ is not attained for $d=3$.

## Counting

Let $P_d(H)$ count inputs $k\ge 0$ with $T_d(k)<H$. At a power of
two $H=2^m$, for every positive $d$,
$
P_d(H)=
\begin{cases}
0,&H\le d^2,\\
\lceil\sqrt{JH}\rceil-dJ,&H>d^2,\quad
J=\left\lfloor\frac{(H-d^2)^2}{4d^2H}\right\rfloor+1.
\end{cases}
$
This is an input count, with multiplicity for even gaps. For odd gaps,
injectivity makes it the count of distinct values below $H$.

For fixed positive odd $d$, let $C_d(X)$ be the number of distinct
values strictly below $X$. The paper-and-pencil estimate at general
cutoffs is
$
C_d(X)=X/(4d)+O_d\!\left(X^{2/3}\log(2X)\right).
$
The density $1/(4d)$ and general-cutoff error estimate are **not Lean
verified** in this folder. See the [counting notes](counting-notes.md).

## Reproduce the verified results

- From this directory, with [elan](https://github.com/leanprover/elan) installed:
  `lake update && lake exe cache get && lake env lean -j 1 -M 2048 ShiftedSquaresXOR.lean`.
  This checks the parity classification, collision construction and
  odd-gap inverse with the pinned Lean 4.34.0-rc2 and mathlib revision.
- In `dyadic/`, run `lean DyadicCount.lean`. This checks the standalone
  closed form and finite-support bound with Lean 4.19.0, without mathlib.
- The [first verification record](verification.txt) and [dyadic
  verification record](dyadic/verification.txt) give the kernel axiom
  checks. `python3 inverse_shifted_xor.py --audit` runs a separate
  computational check of the inverse, not a Lean proof of the Python code.

The consecutive-square case $d=1$ includes [OEIS A224511](https://oeis.org/A224511).
See [Squee451's Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/61561)
for the stronger consecutive-square bijection onto the positive integers
congruent to 1 modulo 4. The earlier partner conjecture for A370574 is
documented [separately](../oeis/A370574/README.md).

OpenAI tools assisted with derivation, Lean formalization, numerical
checks and documentation. The recorded kernel checks do not imply
independent human review or establish priority for the extensions.
