# Checking the six crossings

The section and decimal centre come from [Sabău, section 3](https://arxiv.org/pdf/2612.10134). The section is
$x=(0,0,6/19)^\top+s_1(1,-3,0)^\top+s_2(1,0,2)^\top$.
[orbit.py](orbit.py) treats every decimal as a rational number. The proposed durations only locate intervals to test. No precision estimate for those guesses enters the proof.

## Coordinates and flow

Since $\det W=-404681/4000$, the change of variables $z=Wx+d$ is invertible. On a leg with active set $S$,

$$
\dot z=(-I+WD_S)z+d,\qquad
G=\begin{pmatrix}-I+WD_S & d\\0&0\end{pmatrix}.
$$

The section is $z_1=0$ with increasing $z_1$. The restriction of the other two coordinates to the section has an invertible two by two Jacobian. The code uses its inverse to recover the return displacement and derivative in the original $s$ coordinates. Masks in `LEGS` use bit zero for neuron one.

For a fixed time $t$, `exponential` sums the series for $e^{Gt}$ through degree 84 with integer powers of $20G$ and a common denominator. With $u=\|G\|_\infty t$, each entry of the remainder has magnitude at most

$$
\frac{u^{85}}{85!}\frac{1}{1-u/86}.
$$

The bound follows by comparing consecutive terms. All interval endpoints rounded for storage are rounded outwards to multiples of $2^{-164}$. For $|s|\le h$ and $v=h\|G\|_\infty<1$, the displacement from the midpoint is bounded in infinity norm by $h\|f_{\rm mid}\|_\infty/(1-v)$. Indeed the velocity itself evolves by the homogeneous linear flow, and $e^v\le1/(1-v)$. This bounds the full time slice, including negative offsets.

## Which plane is hit first?

For each leg, `certify_path` subdivides the closed time interval from entry to the start of the exit window. It proves the required signs of all three coordinates on each slice. On the very first slice the entry coordinate starts at zero, so the check uses the strict sign of its derivative there. The six legs need 190 such slices in total.

Each exit window has half-width $2\cdot10^{-8}$. The affine continuation has opposite signs of the exiting coordinate at the two ends. On the whole window that coordinate has strictly signed velocity and the other two coordinates keep their signs. Thus each initial state has exactly one first hit in the window. The two vector fields agree on that plane. The new leg begins there, with the exiting coordinate set exactly to zero. The first crossing of $z_1=0$ is downwards and only the last is upwards.

## A uniform bound on the return derivative

Write $E(t)$ for the homogeneous three by three part of the exponential and $n$ for the exiting coordinate vector. Differentiating the hit condition gives

$$
J_{\rm next}=\left(I-\frac{fn^\top}{n^\top f}\right)E(T)J_{\rm current}.
$$

Transversality bounds the denominator away from zero. For each row of the augmented exponential at the midpoint, the sum of absolute entry bounds times $v/(1-v)$ bounds the change of any entry over the window. This follows from $e^{G(t+s)}=e^{Gt}e^{Gs}$ and the series for $e^{Gs}-I$.

A second, much narrower window encloses the hit of the centre orbit. The checker verifies its inclusion in the larger window and checks both signs again. At every leg the mean value theorem bounds each entry of the state by its centre enclosure enlarged by the corresponding absolute Jacobian row sum times $10^{-9}$. The Jacobian differentiates with respect to the **original** section coordinates, which keeps the enclosures narrow through the successive projections.

After the last leg the derivative norm is at most $0.619993747$ and the centre displacement is below $5\cdot10^{-25}$. Their combination gives a strict self-map of the original closed section box. The contraction mapping theorem gives a unique fixed point there. Transverse return gives orbital attraction. The section box lies in the positive orthant, and $\dot x_i\ge-x_i$ keeps every component positive. A lower bound on its Euclidean distance from the equilibrium at the section exceeds $0.3$. The period enclosure obtained by adding the six windows is $[1.880632320826,1.880632560826]$.
