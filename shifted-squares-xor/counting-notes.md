# Counting notes

## Exact counts at powers of two

For $H=2^m$, $T_d(k)<H$ if and only if the two squares lie in
the same integer quotient block $[jH,(j+1)H)$. Set
$a_j=\lceil\sqrt{jH}\rceil$. This block contributes
$\max(a_{j+1}-a_j-d,0)$. The unrounded widths
$\sqrt{(j+1)H}-\sqrt{jH}$ decrease with $j$. When an unrounded
width is at least $d$, the rounded width is at least $d$; once it
is less than $d$, the rounded width is at most $d$.
For $H>d^2$, the last index with unrounded width at least $d$ is
$\lfloor(H-d^2)^2/(4d^2H)\rfloor$. The sum telescopes to
$a_J-dJ$, with $J$ one more than that last index.
The closed form is checked in [DyadicCount.lean](dyadic/DyadicCount.lean).

## General cutoffs (paper-and-pencil proof)

Write $d=2h+1$, $c=h(h+1)$, and reindex by $k=2x$ if
$x\ge0$ and $k=-2x-d$ if $x\le-h-1$. Then
$
T_d(k)=4G_d(x)+1,\qquad G_d(x)=x^2\oplus(x^2+dx+c).
$
This bijective reindexing omits only $-h,\ldots,-1$. On all the
integers $G_d$ is injective: if $G_d(x)=G_d(y)=t$, then
$d(x-y)=-2((x^2\mathbin{\&}t)-(y^2\mathbin{\&}t))$. For
$x\ne y$, the right side is divisible by $2^{1+v_2(x-y)}$,
whereas the left side has valuation $v_2(x-y)$.

To count $G_d(x)<T$, choose dyadic $M$ with $T\le M<2T$.
Write $A=x^2\bmod M$, $\Delta=dx+c$. The upper bits agree
exactly when $0\le A+\Delta<M$. A dyadic output block of length
$L\mid M$, aligned to a multiple of $L$, selects $M/L$ boxes:
one interval $[iL,(i+1)L)$ for $A$ and one
$[jL,(j+1)L)$ for $A+\Delta$ per $i$. Each box has moving
integer endpoints $a=\max(iL,jL-\Delta)$ and
$b=\min((i+1)L,(j+1)L-\Delta)$. Its width on the support is
$w=(L-|\Delta-(j-i)L|)_+$. The sum of widths divided by $M$
is $L^2/(dM)+O_d(1/M)$, by comparing the piecewise-linear tent
with its integral on unit cells.

Put $g(x)=(x^2-a(x))/M$. On each half of the tent, the deviation
of the hit indicator from $w/M$ is
$\psi(g(x)-w(x)/M)-\psi(g(x))$, where
$\psi(u)=\{u\}-1/2$. The identity uses half-open integer
intervals. Apply Vaaler's finite Fourier approximation of $\psi$
with cutoff $K$, and the van der Corput second-derivative bound
to the quadratic phases. On every subinterval with at most $B$
terms the exponential-sum bound is
$O(B\sqrt{\nu/M}+\sqrt{M/\nu})$ at frequency $\nu>0$.
For $\nu\le M/L$, pair the endpoints before taking absolute
values. The supremum and total variation of their combined
coefficient are $O(L/M)$, yielding $O_d(\sqrt L)$ by partial
summation. For the larger frequencies through $K$, the
$O(1/\nu)$ coefficients give $O_d(L\sqrt{K/M}+\sqrt L)$.
Vaaler's remainder contributes
$O_d(L/K+L\sqrt{K/M}+\sqrt{M/K})$. Thus each box, when
$K\ge M/L$, has error
$
O_d(L/K+L\sqrt{K/M}+\sqrt L+1/M).
$

Take $K$ dyadic of order $M^{1/3}$ and round $T$ down to a
multiple of $\ell=M/K$. The discarded outputs cost at most
$\ell$ by injectivity. Partition the remaining prefix into
aligned dyadic output blocks with distinct lengths $L\ge\ell$.
The block errors, after multiplying by $M/L$, sum to
$O_d(M^{2/3}\log(2M))$. The block main terms add to $T/d$
up to $O_d(\ell)$. Removing the finitely many excluded integers
and undoing $T_d=4G_d+1$ gives the bound in the README.

Reference for the Fourier approximation and exponential-sum estimate:
Stephan Baier, [Lectures on exponential sums](https://www.atmschools.org/sites/default/files/Baier-Lectures_on_expo_sums.pdf).
The analysis in this section is separate from the Lean certificate.
