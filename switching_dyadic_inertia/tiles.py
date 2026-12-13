"""Dyadic covers of closed rectangles. All coordinates and margins are rational."""
from fractions import Fraction as Q
from itertools import product

from exact import add, identity, minors, mul, require, square

X, Y = Q(33, 128), Q(65, 128)
R2 = Q(1, 512)**2
STEP = Q(1, 2**20)
UNIT = (0, 1, 0, 1)
SAFE = ((0, 0, 1), (1, 0, 1))
FULL = ((0, 0, 0),)
LIMIT = 15


def energy(x, y, gamma=0):
    q = (x-X)**2 + (y-Y)**2 - R2 + gamma
    return ((1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 3+q))


def pivot(x, y, gamma=0):
    p = tuple(minors(energy(x, y, gamma), leading=True))
    require(p[:3] == (1, 1, 1), "arrow pivots")
    return p[-1]


def geometry(tile, box=UNIT):
    """Map a normalised dyadic square into the physical rectangle."""
    i, j, k = tile
    a, b, c, d = box
    require(all(type(v) in (int, Q) for v in box) and a < b and c < d, "box")
    hx, hy = Q(b-a, 2 << k), Q(d-c, 2 << k)
    return a+(2*i+1)*hx, c+(2*j+1)*hy, hx, hy


def arrow_test(gamma):
    """A sharper Schur bound when only the final diagonal varies."""
    require(type(gamma) in (int, Q), "inexact damping")

    def test(tile):
        x, y, hx, hy = geometry(tile)
        centre = pivot(x, y, gamma)
        return centre, centre - 2*(abs(x-X)*hx + abs(y-Y)*hy)
    return test


def polynomial_test(coefficients, box=UNIT):
    """General symmetric sum C[i,j] x^i y^j. Test H(centre)-eta I via Bareiss.

    eta bounds the maximum absolute row sum of the perturbation by expanding
    each monomial around the centre and majorising its nonconstant terms.
    """
    require(len(coefficients) > 0, "empty pencil")
    n = len(next(iter(coefficients.values())))
    terms = []
    for (i, j), matrix in coefficients.items():
        require(type(i) is type(j) is int and min(i, j) >= 0, "degree")
        square(matrix, n)
        a = tuple(map(tuple, matrix))
        require(a == tuple(zip(*a)), "asymmetric coefficient")
        terms.append((i, j, a, max(sum(map(abs, row)) for row in a)))

    def test(tile):
        x, y, hx, hy = geometry(tile, box)
        h, eta = ((0,)*n,)*n, 0
        for i, j, a, size in terms:
            v = x**i*y**j
            h = add(h, a, v)
            eta += size*((abs(x)+hx)**i*(abs(y)+hy)**j - abs(v))
        return (min(minors(h, leading=True)),
                min(minors(add(h, identity(n), -eta), leading=True)))
    return test


def children(tile):
    i, j, k = tile
    for y, x in product(range(2), repeat=2):
        yield 2*i+x, 2*j+y, k+1


def assemble(roots, test, limit=LIMIT):
    """Depth-first subdivision. An unresolved region fails the entire proof."""
    require(type(limit) is int and 0 <= limit <= LIMIT, "depth limit")

    def descend(tile):
        centre, bound = test(tile)
        require(centre > 0, "non-positive centre")
        if bound > 0:
            yield tile
        else:
            require(tile[2] < limit, "inconclusive tile")
            for child in children(tile):
                yield from descend(child)

    return [leaf for root in roots for leaf in descend(root)]


def area(tile):
    return Q(1, 4**tile[2])


def verify(roots, leaves, test):
    """Independent order-free prefix check. Areas are in normalised units."""
    require(roots in (SAFE, FULL), "unknown region")
    seen = set()
    for leaf in leaves:
        require(type(leaf) in (list, tuple) and len(leaf) == 3
                and all(type(v) is int for v in leaf), "tile format")
        i, j, k = leaf
        require(0 <= k <= LIMIT and 0 <= i < 1 << k and 0 <= j < 1 << k,
                "tile range")
        require(roots == FULL or (k and 2*j < 1 << k), "outside safe region")
        require(tuple(leaf) not in seen, "duplicate tile")
        seen.add(tuple(leaf))
    for i, j, k in seen:
        require(all((i >> s, j >> s, k-s) not in seen for s in range(1, k+1)),
                "nested tiles")
    total = sum(map(area, seen))
    require(total == sum(map(area, roots)), "uncovered area")
    for tile in seen:
        centre, bound = test(tile)
        require(type(centre) in (int, Q) and type(bound) in (int, Q)
                and min(centre, bound) > 0, "uncertified tile")
    return total


def grids():
    for x, y in (*product((0, 1), repeat=2), (Q(1, 2), Q(1, 2))):
        require(pivot(x, y) > 0, "corner or centre")
    for n in (16, 32, 64):
        for j, i in product(range(n), repeat=2):
            q = pivot(Q(i, n-1), Q(j, n-1))
            require(q > 0, "sampled a negative minor")
            yield q * (512*(n-1))**2


def interior():
    require(pivot(X, Y) == -R2 and pivot(X, Y, 4*STEP) == 0
            and pivot(X, Y, 5*STEP) == STEP, "strict repair threshold")
    # A = -P^{-1}H is non-normal and has PA = -H. At the witness
    # det(-A) < 0, forcing a positive real root of the monic quartic.
    h = energy(X, Y)
    p = tuple(tuple((i+1)*v for v in row) for i, row in enumerate(identity(4)))
    a = tuple(tuple(-Q(v, i+1) for v in row) for i, row in enumerate(h))
    at = tuple(zip(*a))
    require(mul(p, a) == add(((0,)*4,)*4, h, -1)
            and mul(a, at) != mul(at, a), "non-normal generator")
    require(tuple(minors(a, leading=True))[-1] == -R2/24, "unstable generator")

    # Evaluate the Schur determinant in binary64 after rounding inputs.
    x, y = X + Q(1, 512) - Q(1, 2**56), Y + Q(1, 2**33)
    u, v = float(x)-float(X), float(y)-float(Y)
    rounded = u*u+v*v-float(R2)
    require(pivot(x, y) < 0 and rounded == 2.0**-66, "determinant sign reversal")
    return pivot(x, y)
