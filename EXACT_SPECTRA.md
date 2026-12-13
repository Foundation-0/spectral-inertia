# Exact interval, moment and Schur certificates

A five-dimensional example shows the information limit. The first four power sums
are **10, 30, 100, 350** for two positive semidefinite Hermitian matrices. One
has rank four and a gap on $(0,12/25)$. The other has rank five and two
eigenvalues there, counting multiplicity. Both results follow from rational
arithmetic. The construction below works in every dimension $n\ge3$.

```python
from fractions import Fraction
from spectral_inertia import spectral_certificate, spectrum_record, verify_record
from spectral_inertia.examples.cycles import cycle_pair

for matrix in cycle_pair(5):
    s = spectral_certificate(matrix, 0, Fraction(12, 25), k=3)
    print(s.rank_bound, s.count.total, s.window)
    verify_record(spectrum_record(matrix, 0, Fraction(12, 25), k=3))
# 4 0 (0, 2, 1)
# 5 2 (1, 2, 0)
```

The [record format and verification commands](verifier/README.md) include the independent
C implementation. Triples always mean $(n_+,n_-,n_0)$. All bounds below apply to
actual spectral moments. The checkers recompute them from the input matrix.

## 1. Why can the calculation take place over the rationals?

Let $A=A^*\in\mathbb Q(i)^{n\times n}$. Conjugation fixes $v^*Av$.
If $Av=\lambda v$ and $v\ne0$, division by $v^*v>0$ makes $\lambda$ real.
The orthogonal complement of $v$ is invariant, so induction gives an orthonormal
eigenbasis. Over the coefficient field we also have
$\overline{\det(tI-A)}=\det(tI-A^T)=\det(tI-A)$ for a formal variable $t$.
The fixed field is $\mathbb Q$.

Write $p=t^n+c_1t^{n-1}+\cdots+c_n$ and $m_j=\operatorname{tr}A^j$.
Expansion of $p'/p=\sum_\lambda 1/(t-\lambda)$ at infinity, counting repetitions,
gives Newton's identities

$$m_j+\sum_{h=1}^{\min(j-1,n)}c_hm_{j-h}+
\begin{cases}j c_j&j\le n\\0&j>n\end{cases}=0,\qquad m_0=n,\quad j\ge1.$$

Thus with $B_0=I$, $c_j=-\operatorname{tr}(AB_{j-1})/j$ and
$B_j=AB_{j-1}+c_jI$. Each $B_j$ is a real-coefficient polynomial in $A$,
so $AB_j$ is Hermitian. `characteristic_polynomial` checks every imaginary
trace and the full Cayley–Hamilton residual $B_n=0$. The C checker expands
$\det(tI-A)$ by column subsets and checks every imaginary coefficient.
Both work even when the eigenvectors and eigenvalues lie outside $\mathbb Q(i)$.

## 2. Why are signs enough to count roots?

Let $u_1,\ldots,u_d$ be the distinct roots with masses $w_\ell>0$. For
$v_k(t)=(1,t,\ldots,t^{k-1})^T$ define

$$H_k(g)=\sum_\ell w_\ell g(u_\ell)v_k(u_\ell)v_k(u_\ell)^T.$$

These are Hermite trace forms. At a root of multiplicity $w$, multiplication
by a polynomial $h$ on the local quotient by $(t-u)^w$ is triangular with
diagonal $h(u)$, giving trace $w h(u)$. Taking $h=t^{i+j}g$ gives the formula.
Equivalently these are Gram matrices of polynomial evaluations with signed
weights. For $k\ge d$ the evaluation map is onto by interpolation. Sylvester
inertia therefore counts the signs of $g$ on **distinct** nodes, with zero
padding. For smaller $k$, restriction can only decrease each strict index.

In particular `hankel` uses $H_k=H_k(1)=(m_{i+j})$, `square` uses
$G_k=H_k(t^2)$ and `window` uses $L_k=H_k((t-a)(b-t))$, for $0\le i,j<k$.
The positive index of $L_k$ obstructs an empty open interval. At full order
it counts exactly the distinct roots inside. Both endpoints have weight zero.
If $A=P+Q$ as in [Lemma 0](THEOREMS.md), $a\ge0$ and $n_+(Q)\le b_Q$,
interlacing gives $\operatorname{rank}P\ge n_+(L_k)-b_Q$.

**Minimal failure of the alternating-sign bounds.** Take
$A=\left(\begin{smallmatrix}0&1+i\\1-i&0\end{smallmatrix}\right)$.
All odd traces vanish. The linear terms of the bound in Theorem A2 are then
nonpositive and the subtracted square is nonnegative, so its optimum is zero
at every degree. On $(0,2)$ the first localizer is $[-4]$, while
$L_2=\left(\begin{smallmatrix}-4&8\\8&-8\end{smallmatrix}\right)$
has negative determinant and detects one positive eigenvalue. A positive scalar
already saturates the quadratic trace bound. Dimension two is minimal.

### Why do the signed subresultants agree?

Set $D_0=1$, $D_j=\det H_j$. Vandermonde independence gives $D_j>0$
through $j=d$ and zero thereafter. The nonzero Sturm–Habicht sequence in
descending degree starts at $S_0=p,S_1=p'$ and uses

$$S_{j+1}=-\left(\frac{\operatorname{lc} S_j}
{\operatorname{lc} S_{j-1}}\right)^2\operatorname{rem}(S_{j-1},S_j).$$

This regular-degree formula uses the signed subresultant convention of
[Kerber, section 2.3.3](https://www.geometrie.tugraz.at/kerber/kerber_papers/kerber_diss.pdf#page=35).
Here is why there are no skipped degrees before the gcd.

Orthogonalize $1,t,\ldots$ for the positive spectral measure, with monic
polynomials $q_j$. Their squared norms are $D_{j+1}/D_j$ by triangular
elimination, and $q_d=\prod_\ell(t-u_\ell)$. Define

$$T_{j+1}=D_j p(t)\sum_\ell \frac{w_\ell q_j(u_\ell)}{t-u_\ell}.$$

Expansion at infinity kills the first $j$ sums by orthogonality. The next is
$\langle q_j,t^j\rangle=D_{j+1}/D_j$, hence $T_{j+1}$ has degree $n-j-1$
and leading coefficient $D_{j+1}$ for $j<d$. Also $T_1=p'$ and $T_{d+1}=0$.
Multiplication by $t$ is self-adjoint in the evaluation inner product. Hence
$t q_{j-1}=q_j+\alpha q_{j-1}+\beta q_{j-2}$, with earlier coefficients
zero and $\beta=D_jD_{j-2}/D_{j-1}^2$ for $j\ge2$. Substitution yields

$$T_{j+1}=\frac{D_j}{D_{j-1}}(t-\alpha)T_j
-\left(\frac{D_j}{D_{j-1}}\right)^2 T_{j-1}.$$

For $j=1$ the same identity uses $T_0=p$ since $\sum w_\ell=n=D_1$.
This proves the recurrence and $S_j=T_j$. Python verifies **every**
principal coefficient against an independently eliminated Hankel determinant.

At an interior zero of a nonterminal chain member its neighbors have opposite
signs after removal of the common gcd. At a root of $p$ of order $w$,
$p'/p$ has residue $w>0$, giving one downward variation jump. Multiplication
of the whole chain by a common sign preserves variations. Thus
$V(a^+)-V(b^-)$ counts distinct interior roots. One-sided signs come from
the first nonzero Taylor term. Repeating on the monic final gcd counts each
root exactly $w$ times and gives both excluded endpoint masses.

C checks the same counts via Hermite inertia and shifted Descartes variations.
After removing trailing zeros from $p(t+x)$, the variations for $t$ and
$-t$ sum to at most its remaining degree (inspect each gap in the exponents).
All roots are real, so both Descartes upper bounds must be equalities. Subtract
the counts above $a$ and above $b$, then subtract the mass at $b$.

## 3. Why can a short moment prefix force rank?

Let $r=\operatorname{rank}G_k$. The columns $t,\ldots,t^r$ evaluated on the
spectrum are independent and span the columns through $t^k$ by Vandermonde
rank on nonzero nodes. With $v=(m_1,\ldots,m_r)^T$,

$$R_k=v^TG_r^{-1}v=n-\frac{D_{r+1}}{\det G_r}
\le\operatorname{rank} A,\qquad R_1=m_1^2/m_2.$$

Use empty determinant one and zero gain when $r=0$. This is the squared
projection norm of the constant one onto that span. Every vector in the
span vanishes on zero eigenvalues. The determinant formula follows by
bordering $G_r$ with the constant column. C instead uses a zero corner
and divides the negative bordered determinant by $\det G_r$.
Thus $\max(r,\lceil R_k\rceil)$ bounds rank even for indefinite matrices.
The bound $R_k$ increases weakly and becomes exact as soon as $k$ covers
the distinct nonzero nodes, by interpolation of their indicator.

The `flat` flag tests $\operatorname{rank}H_{k+1}=\operatorname{rank}H_k$.
The left rank equals $r+\mathbf1_{R_k<n}$ by the same projection argument.
For a finite spectral measure flatness means $d\le k$. A monic kernel
polynomial of least degree vanishes on every atom because its squared norm
is zero, so it forces all subsequent moment recurrences. This is the finite
univariate case of [Curto and Fialkow's flat extension theory](https://arxiv.org/pdf/math/0507067).
Repeated nodes illustrate why the Hankel rank alone can be much smaller than
matrix rank.

### A sharp threshold for rank and an open gap

Let $U_\pm$ shift around an $n$-cycle, multiplying the wrap by $\pm1$.
Take $A_\pm=2I-U_\pm-U_\pm^*=(I-U_\pm)^*(I-U_\pm)$ and conjugate by
$\operatorname{diag}(i,1,\ldots,1)$. These are signed cycle Laplacians
in a complex basis. The adjacency spectra are classical, as in
[Mathai and Zaslavsky, Theorem 2](https://arxiv.org/pdf/1303.3082#page=4). Their ranks are $n-1,n$. A closed walk of length $j<n$
cannot wind around the cycle, so its sign is unchanged. At length $n$ only
the two orientations of a full turn change sign, giving
$m_n^- - m_n^+=-4n(-1)^n$. Newton's identities determine the entire spectrum
from $n$ moments. Thus **dimension $n$ is minimal for ambiguity after $n-1$
moments**, including in the PSD class.

The angles are $2\pi l/n$ and $(2l+1)\pi/n$, respectively, since
$U_\pm^n=\pm I$ and successive shifts of one coordinate form a basis.
The eigenvalues $2-2\cos\theta$ are used only in this proof.
For $2j<n$, write the residual polynomial $q(0)=1$, $\deg q\le j$, as
$q(2-2\cos\theta)=\sum_{h=0}^j c_h\cos(h\theta)$, with $\sum c_h=1$.
On either grid the mean square is $c_0^2+\tfrac12\sum_{h>0}c_h^2$
by summing geometric progressions. Its minimum is $1/(2j+1)$ by
Cauchy–Schwarz, attained with $c_h=2c_0$ for $h>0$. Hence

$$R_j^+=R_j^-=\frac{2jn}{2j+1}\quad(2j<n),\qquad
(R_k^+,R_k^-)=(n-1,n),\quad k=\lceil n/2\rceil.$$

At this $k$ there are at most $k$ distinct nonzero nodes on either grid.
The same threshold separates $n_+(L_k)$ on $(0,12/n^2)$. Indeed the first
positive periodic value is $4\sin^2(\pi/n)\ge16/n^2$, while the two lowest
antiperiodic values coincide at $4\sin^2(\pi/(2n))<\pi^2/n^2<12/n^2$.
The next is at least $36/n^2$ by concavity of sine on $[0,\pi/2]$.
Zero has localizing weight zero, so interpolation on nonzero nodes gives
positive indices $0,1$ and interval masses $0,2$. Every smaller localizer
is identical on the two inputs, hence has positive index zero.

At $n=3$ the spectra are $(0,3,3)$ and $(1,1,4)$ with $(m_1,m_2)=(6,18)$.
At $n=5$ the old quartic bound gives four for both, and the sixth-order
moment certificate proves five for the twist. The contribution here is a joint rank and gap regression family with a
proved threshold. There is no claim of priority for the underlying formulas.

### Sharp trace bounds and a closed-form noise witness

Put $\mu=m_1/n$, $v=m_2/n-\mu^2$, and $s=\lambda_{\max}-\lambda_{\min}$.
For $n>1$, each extreme's squared distance from $\mu$ is in
$[v/(n-1),(n-1)v]$, and

$$\frac{n^2v}{\lfloor n^2/4\rfloor}\le s^2\le2nv.$$

For the upper distance bound apply Cauchy–Schwarz to the other $n-1$
centered values. The product of the two extreme distances is at least $v$
by averaging $(t-\lambda_{\min})(\lambda_{\max}-t)\ge0$, giving the lower
distance bound. One outlier attains both. For spread, bound the squared
difference by twice the sum of the centered squares, tight at opposite
extremes with the remaining values at the mean. In the reverse direction
$n^2v=\sum_{i<j}(\lambda_i-\lambda_j)^2$ is separately convex, hence maximized
at endpoints with the two counts as balanced as possible. The scalar case
has zero spread. See [Wolkowicz and Styan on trace bounds](https://www.math.uwaterloo.ca/~hwolkowi/henry/reports/bndseigstrcs.pdf).

For [Theorem A3](THEOREMS.md), fix $\tau\ge0$ and write
$U=m_3+2\tau m_2+\tau^2m_1$, $V=m_4+2\tau m_3+\tau^2m_2$.
At peak $x>0$ the trace before clipping and subtraction is $(L(x)U-V)/M(x)$.
Since $M'=L'x(x+\tau)^2$, $L'>0$ and $M=x(x+\tau)^2(L-x)$, its derivative
has sign $V-xU$. For $U>0$ the unique maximum is at $V/U$, with value
$U^4/[V(V+\tau U)^2]$. Otherwise the clipped bound is zero, since
$V=\sum t^2(t+\tau)^2\ge0$. This removes the search and its rounding error.

## 4. Why can a finite record certify a continuum?

For $M=\left(\begin{smallmatrix}A&B\\B^*&D\end{smallmatrix}\right)$ with
$A$ invertible, right multiplication by
$T=\left(\begin{smallmatrix}I&-A^{-1}B\\0&I\end{smallmatrix}\right)$
and left multiplication by $T^*$ gives
$A\oplus(D-B^*A^{-1}B)$. The map $v\mapsto Tv$ bijects positive and negative
subspaces and preserves nullity. Inertia therefore adds across the two blocks.

`schur_certificate` forms the leading determinants $\Delta_j$ as polynomials.
Bordering uses $\det(tI-M)=(t-d)\det(tI-A)-u^*\operatorname{adj}(tI-A)u$
for last column $(u,d)$. Starting at a block of order $s$, Bernstein
coefficient minima and maxima enclose each $\Delta_j$ throughout the closed
box by [Theorem B1](THEOREMS.md). A strict sign at $s$ makes one anchor
inertia valid everywhere by connectedness. Subsequent scalar pivots have
sign $\operatorname{sgn}(\Delta_j/\Delta_{j-1})$. An inconclusive hull
raises `CertError`. A sign certificate is sufficient and can fail even on a
nonsingular family.

For a crossing, divide $\Delta_n$ exactly by $x_0-c$ and certify a strict
sign for the quotient $F$ throughout the box. The final pivot is
$(x_0-c)F/\Delta_{n-1}$. On the entire wall the kernel has dimension one,
and $\partial_{x_0}\det M=F\ne0$, so the zero eigenvalue crosses transversely.
At a boundary face, the exterior triple refers only to a sufficiently small
polynomial continuation, guaranteed by compactness and the strict signs.

For instance, take $z=x+iy$ and
$M=\left(\begin{smallmatrix}1&z\\\bar z&|z|^2+(x-1/2)(1+y^2)\end{smallmatrix}\right)$.
On $[0,1]^2$ the quotient has Bernstein range $[1,2]$. The three inertias
are $(1,1,0),(1,0,1),(2,0,0)$ and the wall kernel is spanned by $(-z,1)^T$.
With bottom right entry $1+|z|^2$, both minors are one on every box,
including $[-10,10]^2$ where the unsubdivided residual test is inconclusive.

## 5. Which assumptions are essential?

* The discriminant $\det H_n=\prod_{i<j}(\lambda_i-\lambda_j)^2$ vanishes
  at collisions. Zero belongs to the spectrum exactly when $p(0)=0$.
  These conditions differ. The family $\operatorname{diag}(1+x,1-x)$
  collides at $x=0$ with unchanged inertia, while $\operatorname{diag}(1,x)$
  crosses zero there with simple spectrum. A zero of even order, as in
  $\operatorname{diag}(1,x^2)$, may merely touch.
* For $\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ the
  characteristic polynomial is real but the roots are $\pm i$. Positivity of
  the inner product and self-adjointness are what make the real-node
  evaluation proof work. A zero determinant alone supplies no direction of
  crossing, and finite samples cannot rule out an unsampled zero.
* At the algebraic level the required information is the sign of a rational
  number, decided by its numerator with a positive denominator. When the
  observations agree through order $n-1$, no precision or change of basis
  recovers the missing moment. The cycle pair witnesses that limit exactly.
