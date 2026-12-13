"""Enclose a Poincaré map using only rational arithmetic.

Work in z = Wx + d. The event planes are then coordinate planes and each
affine generator (in homogeneous coordinates) is an integer matrix / 20.
The decimal durations below are suggestions, never trusted crossing times.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

from exact import det, identity, mul, require, transpose
from switching import D, D20, EQUILIBRIUM, W, W20

# Section coordinates from Sabău, arXiv:2612.10134v1, section 3.
C = (Q("-0.2348018991955592792407544"), Q("0.2654944161691461931485509"))
BASE = (0, 0, Q(6, 19))
BASIS = ((1, 1), (-3, 0), (0, 2))
RADIUS = Q(1, 10**9)
LEGS = (
    (7, 0, "0.52498758125348064335139541095216084130684148805568"),
    (6, 2, "0.27359193960106711203775297099535049451241796303674"),
    (2, 2, "0.50031901864626789429272682642415639097590980725032"),
    (6, 1, "0.17641369113123416907393752223855894640740766532483"),
    (4, 1, "0.20834935304172174628788088685146527399536492457257"),
    (6, 0, "0.19697085715473091164738040135112098454826272492542"),
)


class Ball:
    """A closed interval with exact rational centre and non-negative radius."""

    __slots__ = ("c", "r")

    def __init__(self, c, r=0):
        require(type(c) in (int, Q) and type(r) in (int, Q) and r >= 0, "invalid ball")
        self.c, self.r = c, r

    def __add__(self, other):
        if isinstance(other, Ball):
            return Ball(self.c + other.c, self.r + other.r)
        return Ball(self.c + other, self.r)

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, Ball):
            return Ball(self.c*other.c, self.r*abs(other.c) + self.bound()*other.r)
        return Ball(self.c*other, self.r*abs(other))

    __rmul__ = __mul__

    def bound(self):
        return abs(self.c) + self.r

    def inverse(self):
        require(abs(self.c) > self.r, "non-transverse event")
        factor = Q(1, self.c**2-self.r**2)
        return Ball(self.c*factor, self.r*factor)

    def rounded(self):
        # Round the endpoints outwards to keep compositions small.
        scale = 1 << 164
        lo = ((self.c-self.r)*scale) // 1
        hi = -(((-self.c-self.r)*scale) // 1)
        return Ball(Q(hi+lo, 2*scale), Q(hi-lo, 2*scale))


def apply(a, v):
    return mul((v,), transpose(a))[0]


def norm(a):
    return max(sum(map(abs, row)) for row in a)


def generator(mask):
    return tuple(tuple((x if mask & (1 << j) else 0) - 20*(i == j)
                       for j, x in enumerate(row)) + (D20[i],)
                 for i, row in enumerate(W20)) + ((0, 0, 0, 0),)


ORDER = 84


@lru_cache(maxsize=8)
def powers(g):
    p = [identity(4)]
    for _ in range(ORDER):
        p.append(mul(p[-1], g))
    return tuple(tuple(zip(*rows, strict=True)) for rows in zip(*p, strict=True))


def exponential(g, t):
    """exp(g*t/20) with a geometric majorant of the Taylor tail in infinity norm."""
    size = norm(g)*t/20
    require(0 <= size < ORDER+2, "Taylor range")
    tail = size**(ORDER+1)/factorial(ORDER+1)/(1-size/(ORDER+2))
    # Put the coefficients over one denominator, ORDER! (20 den t)^ORDER.
    a, b = t.numerator, 20*t.denominator
    denominator = factorial(ORDER) * b**ORDER
    coefficients = [denominator]
    for j in range(1, ORDER+1):
        term, rest = divmod(coefficients[-1]*a, b*j)
        require(rest == 0, "Taylor scaling")
        coefficients.append(term)

    def entry(terms):
        value = sum(x*c for x, c in zip(terms, coefficients, strict=True))
        return Ball(Q(value, denominator), tail).rounded()
    return tuple(tuple(entry(terms) for terms in row) for row in powers(g))


def velocity(g, z):
    return tuple((v*Q(1, 20)).rounded() for v in apply(g[:3], (*z, Ball(1))))


def flow(e, z):
    return tuple(v.rounded() for v in apply(e[:3], (*z, Ball(1))))


def tube(g, e, z, h):
    """Bound z(mid+s), |s| <= h, by integrating a bound on the velocity."""
    mid = flow(e, z)
    u = h*norm(g)/20
    require(0 <= u < 1, "time slice too long")
    # e^u <= 1/(1-u). This also works backward from the midpoint.
    width = h*max(v.bound() for v in velocity(g, mid))/(1-u)
    return tuple((x + Ball(0, width)).rounded() for x in mid)


def signed(v, mask, i):
    return (v.c if mask & (1 << i) else -v.c) > v.r


def certify_path(g, mask, start, entry, end):
    """Cover the pre-exit leg by closed time intervals, including t = 0."""
    stack = [(Q(0), end, 0)]
    count = 0
    while stack:
        lo, hi, level = stack.pop()
        mid, h = (lo+hi)/2, (hi-lo)/2
        if h*norm(g) < 10:
            z = tube(g, exponential(g, mid), start, h)
            if all(signed(velocity(g, z)[i] if lo == 0 and i == entry else z[i], mask, i)
                   for i in range(3)):
                count += 1
                continue
        require(level < 36, "unresolved intermediate crossing")
        stack.extend(((lo, mid, level+1), (mid, hi, level+1)))
    return count


def bracket(g, mask, start, event, t, h):
    require(0 < h < t, "invalid event window")
    before = flow(exponential(g, t-h), start)
    after = flow(exponential(g, t+h), start)
    require(signed(before[event], mask, event)
            and signed(after[event], mask ^ (1 << event), event), "exit bracket")
    e = exponential(g, t)
    z = tube(g, e, start, h)
    require(all(i == event or signed(z[i], mask, i) for i in range(3)), "other event")
    f = velocity(g, z)
    require(signed(f[event], mask ^ (1 << event), event), "exit orientation")
    return e, f, tuple(Ball(0) if i == event else v for i, v in enumerate(z))


def hit_derivative(g, e, f, event, h, jac):
    # For |s| <= h, E(t+s)-E(t) = E(t)(exp(Gs)-I).
    u = h*norm(g)/20
    propagated = []
    for row in e[:3]:
        width = sum(v.bound() for v in row)*u/(1-u)
        propagated.append(tuple(v + Ball(0, width) for v in row[:3]))
    j = mul(propagated, jac)
    # Differentiate z_event(T(s),s)=0, then project along the flow.
    dt = tuple(v*f[event].inverse()*(-1) for v in j[event])
    return tuple(tuple(Ball(0) if i == event else (v+f[i]*w).rounded()
                       for v, w in zip(row, dt, strict=True))
                 for i, row in enumerate(j))


def verify_orbit():
    require(det(W) != 0, "singular change of coordinates")
    x = tuple(v+w for v, w in zip(BASE, apply(BASIS, C), strict=True))
    spread = norm(BASIS)*RADIUS
    offsets = [max(0, abs(u-v)-spread) for u, v in zip(x, EQUILIBRIUM, strict=True)]
    require(min(x) > spread and sum(v*v for v in offsets) > Q(9, 100), "section separation")
    z = tuple(Ball(v+w) for v, w in zip(apply(W, x), D, strict=True))
    jac = mul(W, BASIS)
    require(z[0].bound() == 0 and jac[0] == (0, 0), "section plane")
    (a, b), (c, d) = jac[1:]
    inv = tuple(tuple(v/(a*d-b*c) for v in row) for row in ((d, -b), (-c, a)))
    jac = tuple(tuple(Ball(v) for v in row) for row in jac)
    initial = z
    total = Ball(0)
    entry, active = 0, 7
    pieces = 0
    for index, (mask, event, suggestion) in enumerate(LEGS):
        require(mask == active and z[entry].bound() == 0, "itinerary")
        g = generator(mask)
        t = Q(suggestion)
        # Re-centre the whole section image by the mean value theorem.
        start = tuple(v + Ball(0, RADIUS*sum(w.bound() for w in row))
                      for v, row in zip(z, jac, strict=True))
        require(start[entry].bound() == 0, "section projection")
        h = Q(2, 10**8)
        mid = Q((t*10**12)//1, 10**12)
        total += Ball(mid, h)
        pieces += certify_path(g, mask, start, entry, mid-h)
        e, f, _ = bracket(g, mask, start, event, mid, h)
        jac = hit_derivative(g, e, f, event, h, jac)
        # The centre is a single orbit. Its tighter window must be nested.
        small = Q(1, 10**(39-3*index))
        require(abs(t-mid)+small < h, "centre window")
        _, _, z = bracket(g, mask, z, event, t, small)
        active ^= 1 << event
        entry = event
    require(active == 7 and entry == 0, "return orientation")
    delta = apply(inv, tuple(a + (-b.c) for a, b in zip(z[1:], initial[1:], strict=True)))
    error = max(v.bound() for v in delta)
    contraction = max(sum(v.bound() for v in row) for row in mul(inv, jac[1:]))
    require(error + contraction*RADIUS < RADIUS, "invariant section")
    require(error < Q(5, 10**25) and contraction < Q(31, 50), "contraction")
    require(total.c-total.r > Q("1.88062") and total.c+total.r < Q("1.88064"), "period")
    return pieces, error, contraction, total
