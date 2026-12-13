"""Exact stability checks and separating matrices for small switched systems."""
from fractions import Fraction as Q
from math import factorial

from exact import add, det, identity, minors, mul, outer, psd, rejects, require, square, transpose

# Equation (2) in Sabău, arXiv:2612.10134v1. Rows of W, then d.
W20 = ((-114, -38, 57), (76, 19, 57), (0, -76, 19))
D20 = (-18, -56, 77)
W = tuple(tuple(Q(c, 20) for c in row) for row in W20)
D = tuple(Q(c, 20) for c in D20)
EQUILIBRIUM = tuple(Q(c, 912742) for c in (4333, 912818, 906966))


def mode(w, mask):
    return add(tuple(tuple(x if mask & (1 << i) else 0 for x in row)
                     for i, row in enumerate(w)), identity(len(w)), -1)


def hurwitz(a):
    """Coefficients of det(sI-A) for a Hurwitz cubic."""
    square(a, 3)
    m = tuple(minors(a))
    b, c, d = -sum(m[:3]), sum(m[3:6]), -m[6]
    require(min(b, c, d, b*c-d) > 0, "failed Routh test")
    return b, c, d


def network(w, d, x):
    square(w, 3)
    require(len(d) == len(x) == 3 and all(type(e) in (int, Q) for e in (*d, *x)),
            "invalid rational state")
    b = add(identity(3), w, -1)
    require(min(minors(b)) > 0, "failed P-matrix test")
    require(min(x) > 0 and mul((x,), transpose(b))[0] == tuple(d), "equilibrium")
    # Also check uniqueness directly. Every support gives an invertible affine
    # system. Solve all eight by Cramer's rule and keep feasible solutions.
    solutions = set()
    coefficients = []
    for mask in range(8):
        a = mode(w, mask)
        coefficients.append(hurwitz(a))
        rhs = tuple(-v if mask & (1 << i) else 0 for i, v in enumerate(d))
        cols = transpose(a)
        y = tuple(det(cols[:i] + (rhs,) + cols[i+1:])/det(a) for i in range(3))
        u = mul((y,), transpose(w))[0]
        if all(v == max(0, z+e) for v, z, e in zip(y, u, d, strict=True)):
            solutions.add(y)
    require(solutions == {tuple(x)}, "ambiguous fixed point")
    return coefficients


def obstruction(modes, duals, *, discrete=False):
    """Check the trace separator for any finite set of rational square modes."""
    require(modes and len(modes) == len(duals), "unpaired modes")
    n = len(modes[0])
    total = ((0,)*n,)*n
    mass = 0
    for a, y in zip(modes, duals, strict=True):
        square(a, n)
        square(y, n)
        psd(y)
        mass += sum(y[i][i] for i in range(n))
        left = mul(a, y)
        term = (add(mul(left, transpose(a)), y, -1) if discrete
                else add(left, transpose(left)))
        total = add(total, term)
    require(mass > 0, "zero separator")
    psd(total)
    return total


def schur(m, radius):
    """Degree two Schur test after rescaling the open disc."""
    square(m, 2)
    require(type(radius) in (Q, int) and radius > 0, "disc radius")
    tr = m[0][0] + m[1][1]
    d = det(m)
    require(radius**2 > abs(d) and radius**2+d > radius*abs(tr), "failed Schur test")


def pair(a, b):
    """Nilpotent modes. All convex mixtures have trace 0 and det ab t(1-t)."""
    left = ((0, a), (0, 0))
    right = ((0, 0), (-b, 0))
    for m in (left, right):
        schur(m, Q(1, 2))
    # 4t(1-t) = 1-(2t-1)^2. The entire segment passes with k=3.
    require(1 < a*b < 4*Q(7, 8)**2, "product or segment bound")
    product = mul(left, right)
    require(det(product) == 0 and product[0][0]+product[1][1] == -a*b,
            "product eigenvalue")
    rejects(schur, product, 1)
    return left, right


def unit_dwells(modes):
    """An externally switched trajectory on the invariant plane x3=0."""
    factors = []
    for a in modes:
        require(a[2][:2] == (0, 0), "invariance")
        n = add(tuple(row[:2] for row in a[:2]), identity(2))
        require(mul(n, n) == ((0, 0), (0, 0)), "square-zero shear")
        factors.append(add(identity(2), n))  # exp(A) = exp(-1) (I+N)
    product = mul(*factors)
    require(det(product) == 1 and product[0][0]+product[1][1] == -14, "return map")
    # z²+14z+1 changes sign to the left of -8. For exp(2), the term
    # ratios after the seventh term are at most 1/4.
    upper = sum(Q(2**i, factorial(i)) for i in range(7)) + Q(4*2**7, 3*factorial(7))
    require(upper < 8 and (-8)**2 - 14*8 + 1 < 0, "periodic growth")


def rounding_example():
    """A binary64 diagonal Lyapunov solve accepts both rounded gains."""
    a = Q(123218485804856775, 2**56)
    b = Q(84277887763658407, 2**57)
    modes = pair(a, b)
    # Weight Y2 by a² so the first diagonal of the sum cancels.
    dual = obstruction(modes, (outer((0, 1)), outer((a, 0))), discrete=True)
    require(dual == ((0, 0), (0, (a*b)**2-1)), "near-boundary separator")
    x, y = float(a), float(b)
    p = x/y
    require(x*y < 1 and p-x*x > 0 and 1-y*y*p > 0, "binary64 residuals")
    require(Q(x)**2 < Q(p) and Q(y)**2*Q(p) < 1, "rounded model")
    return a*b-1


def verify_switching():
    c = network(W, D, EQUILIBRIUM)[-1]
    require(det(W) == Q(-404681, 4000) and c == (Q(34, 5), Q(7489, 400), Q(456371, 4000))
            and c[0]*c[1]-c[2] == Q(52881, 4000), "Sabău invariants")
    sabau = obstruction([mode(W, i) for i in (2, 4)],
                        [outer((0, 1, 1)), outer((0, 1, -1))])
    require(sabau == ((0, 0, 0), (0, Q(72, 20), Q(-19, 20)), (0, Q(-19, 20), Q(110, 20))),
            "Sabău dual")

    y = (outer((1, -1, 0)), outer((1, 1, 0)))
    for g in (Q(2), Q(5, 2), Q(4)):
        w = ((0, -g, 0), (g, 0, 1), (1, 0, 0))
        network(w, (1+g, -g, 0), (1, 1, 1))
        modes = [mode(w, i) for i in (1, 2)]
        continuous = obstruction(modes, y)
        u = 2*g-4
        require(continuous == ((u, 0, 0), (0, u, 0), (0, 0, 0)), "cyclic dual")
    unit_dwells(modes)
    a, b = pair(Q(3, 2), Q(3, 2))
    discrete = obstruction([a, b], [outer((0, 1)), outer((1, 0))], discrete=True)
    require(discrete == ((Q(5, 4), 0), (0, Q(5, 4))), "discrete separator")
    rounding_example()

    # Missing mass, a wrong assignment and matrices defeating leading-only PSD.
    zero = ((0,)*3,)*3
    rejects(obstruction, modes, (zero, zero))
    rejects(obstruction, modes, y[::-1])
    rejects(psd, ((0, 0), (0, -1)))
    rejects(psd, ((1, 1), (0, 1)))
    rejects(hurwitz, identity(3))
    rejects(network, W, D, (1, 1, 1))
    require(det(((0, 1), (1, 0))) == -1, "row pivot")
    return continuous, discrete, sabau
