# Stable modes, unstable products and gaps between samples

All eight linear modes of [Şerban Sabău’s three-neuron network](https://arxiv.org/abs/2612.10134) are Hurwitz. Two of them already rule out a common quadratic Lyapunov function. The stronger statement about the actual trajectory needs a separate argument, because the state determines which mode comes next.

The same distinction matters for a parameter sweep. A four-dimensional example below passes all 5,376 grid tests. Its generator has a positive real eigenvalue at a rational point between the samples.

## Reproduce the checks

Run from this directory with Python 3.10 or later. The full replay also uses Linux, GCC with ASan and UBSan, and Lean 4.36.0.

```sh
python3 -I -B check.py --details
python3 -I -B check.py --emit | diff - covers.json
python3 -I -B check.py --verify covers.json
python3 -I -B replay.py
```

`replay.py` compares the default JSON byte for byte across three isolated Python runs and two C11 builds. It compiles both Lean files, checks every theorem's axiom report and runs `leanchecker --fresh` on each module. Build products stay in a temporary directory.

## What excludes a common quadratic?

Take $\dot x=-x+[Wx+d]_+$ and write $A_S=-I+D_SW$, where $D_S$ keeps the rows in $S$. We use one-based neuron indices. [switching.py](switching.py) computes the cubic coefficients of every mode and tests $a_1,a_2,a_3>0$ and $a_1a_2>a_3$. It checks the seven principal minors of $I-W$ by Bareiss elimination and solves all eight candidate equilibrium systems, keeping only points that satisfy the rectifier equation.

For a continuous mode define $L_A(Y)=AY+YA^\top$. For a discrete map use $L_M(Y)=MYM^\top-Y$. The Farkas certificate consists of positive semidefinite $Y_k$ with nonzero total trace and $S=\sum_k L_k(Y_k)\succeq0$. We check **all** principal minors for semidefiniteness. Leading minors alone can miss a negative diagonal after a zero pivot.

If $P\succ0$ gave strict decay in each mode, cyclicity of trace would give

$$
0>\sum_k \operatorname{tr}(Y_k L_k^*(P))=\operatorname{tr}(PS)\ge0,
$$

where the adjoint is $A^\top P+PA$ or $M^\top PM-P$. The strict inequality follows because at least one multiplier is nonzero. In each example the multipliers are $vv^\top$ for the vectors in the table. Omitted modes have zero weight.

| System | Modes in order | Vectors | Residual $S$ |
|---|---|---|---|
| Sabău | $\{2\},\{3\}$ | $(0,1,1),(0,1,-1)$ | zero first row and column, lower block $\frac1{20}\begin{pmatrix}72&-19\\-19&110\end{pmatrix}$ |
| Cyclic family | $\{1\},\{2\}$ | $(1,-1,0),(1,1,0)$ | $(2g-4)\operatorname{diag}(1,1,0)$ |
| Discrete pair | $M_1,M_2$ | $(0,1),(1,0)$ | $\frac54 I$ |

### A return to the same switching plane

For [Sabău, arXiv:2612.10134, equation (2) and section 3](https://arxiv.org/pdf/2612.10134), the inputs are

$$
20W=\begin{pmatrix}-114&-38&57\\76&19&57\\0&-76&19\end{pmatrix},
\qquad 20d=(-18,-56,77)^\top.
$$

The full cubic has Routh margin $52881/4000$. The unique equilibrium is $(4333,912818,906966)^\top/912742$. [orbit.py](orbit.py) uses the published section and centre, a smaller radius $10^{-9}$ and an independent rational enclosure of the flow. It verifies the six successive active sets

$$
123\to23\to2\to23\to3\to23\to123.
$$

The return map moves the centre by less than $5\cdot10^{-25}$ in infinity norm and has derivative norm below $0.62$ throughout the section box. It therefore maps the closed box strictly inside itself and contracts. The attracting periodic orbit has period in $[1.88062,1.88064]$ and crosses more than $0.3$ from the equilibrium. [The enclosure argument](RETURN_MAP.md) explains how to audit the switching times.

### What free switching can do

Our second family uses

$$
W_g=\begin{pmatrix}0&-g&0\\g&0&1\\1&0&0\end{pmatrix},
\qquad d=(1+g,-g,0)^\top.
$$

The checks cover $g=2,5/2,4$, each with equilibrium $(1,1,1)$. At $g=2$ the dual residual vanishes exactly. At $g=4$ the full cubic is $s^3+3s^2+19s+21$. Under **external** switching, one unit each in modes $\{2\}$ then $\{1\}$ gives the return matrix $e^{-2}\begin{pmatrix}-15&-4\\4&1\end{pmatrix}$ on $x_3=0$. The unscaled polynomial $z^2+14z+1$ has a root below $-8$ and the exponential series gives $e^2<8$. This proves growth for that schedule. A state-dependent cycle is only claimed here for Sabău’s network.

For the discrete case take $M_1=a e_1e_2^\top$, $M_2=-b e_2e_1^\top$ and $a=b=3/2$. Both square to zero. Every convex mixture has trace zero and determinant $ab\,t(1-t)\le9/16<(7/8)^2$, so the whole segment passes the strict Schur test. Yet $M_1M_2$ has eigenvalue $-9/4$.

There is also a rounding trap. Set $a=123218485804856775/2^{56}$ and $b=84277887763658407/2^{57}$. With the binary64 inputs $x,y$, the diagonal solve $P=\operatorname{diag}(1,x/y)$ gives two positive decay residuals, even on exact replay of the rounded data. For the original gains $ab>1$. The dual vectors $e_2,a e_1$ give $S=\operatorname{diag}(0,(ab)^2-1)$.

## Certifying a whole rectangle

[S. J. Walters and A. P. Bassom, arXiv:2612.03003, sections 7–8](https://arxiv.org/pdf/2612.03003) combine local inertia arguments with exact rectangle coverage. We use that idea on a finite real symmetric polynomial pencil. The fluid spectrum and critical Reynolds number lie outside this calculation.

On $[0,1]^2$ let $X=33/128$, $Y=65/128$ and

$$
q=(\alpha-X)^2+(R-Y)^2-2^{-18}+\gamma,\qquad
H=\begin{pmatrix}I_3&\mathbf1\\\mathbf1^\top&3+q\end{pmatrix}.
$$

The leading minors are $1,1,1,q$. For $P=\operatorname{diag}(1,2,3,4)$ the non-normal generator $A=-P^{-1}H$ satisfies $A^\top P+PA=-2H$. At $\gamma=0$ all corners, the centre and each endpoint grid $i/(n-1),j/(n-1)$ for $n=16,32,64$ pass. At $(X,Y)$ the inertia is three positive and one negative. Since $\det(-A)=q/24<0$, the monic characteristic polynomial has a positive real root.

At $(X+2^{-9}-2^{-56},Y+2^{-33})$ the exact determinant is negative. Evaluating the reduced Schur expression in binary64 gives $+2^{-66}$ because the first coordinate rounds to the boundary. Forming $3+q$ first loses the residual altogether.

For a tile centred at $(x,y)$ with half-widths $h,k$, dropping the non-negative quadratic remainder gives the lower bound $q(x,y)-2h|x-X|-2k|y-Y|$. Subdivide until that bound is strictly positive.

| Region | Damping $\gamma$ | Leaves | Exact area | Least tile bound |
|---|---:|---:|---:|---:|
| $R\le1/2$ | 0 | 41 | $1/2$ | $7/262144$ |
| Full square | $5/2^{20}$ | 64 | 1 | $1/2^{20}$ |

The infimum damping is $2^{-18}$ and gives a singular matrix at $(X,Y)$. Strict positivity has no least rational shift. The smallest passing multiple of $2^{-20}$ is $5/2^{20}$.

In [covers.json](covers.json), `[i,j,k]` denotes the closed square from $(i,j)/2^k$ to $(i+1,j+1)/2^k$. [tiles.py](tiles.py) checks containment, rejects duplicates and ancestor pairs, adds the exact areas and recomputes every margin. Distinct dyadic squares then have disjoint interiors. Any uncovered point would have a relatively open neighbourhood of positive area, since the finite union is closed. Adjacent tiles share edges. The tests accept 64 seeded refinements and reject all 128 matched deletions and equal-area substitutions.

For other symmetric polynomials, `polynomial_test` takes a dictionary of matrix coefficients indexed by degree pairs and an arbitrary rational rectangle. It bounds the perturbation by an absolute row sum $\eta$ and checks $H_{\rm centre}-\eta I$ by Sylvester’s criterion. A depth limit with unresolved tiles fails the check.

## What each replay establishes

* [Dual.lean](Dual.lean) proves the trace obstruction for sums of rank-one tests and Gram residuals, clearing rational denominators. It also gives the separation argument for any additive trace sign test and checks both networks and the discrete pair.
* [Tiles.lean](Tiles.lean) proves the grid inequalities, interior obstruction, area sums, pointwise Schur bound and lattice minimum. The ordered scalar interface states the arithmetic and distance laws used on non-negative real coordinates. Lean does not construct the reals or verify the ODE integration.
* [engine.c](engine.c) independently reconstructs the fixed examples. It verifies adjacent Morton intervals for the covers and uses integer Schur elimination for the arrow matrix. The shared JSON includes the continuous diagonal, four times the discrete diagonal, twenty times the upper triangle for Sabău and a word-wise FNV digest of tile data and grid determinants. The digest is a reproducibility check.
* `--bench` times the specialised centre and whole-tile test over every square at depths 0 through 12 for both shifts. The 44,739,242 checks include failures. The CPU rate excludes assembly. The replay also reports wall time throughput including process startup and the fixed C checks. Neither rate measures a general matrix factorisation or the rational orbit proof.
