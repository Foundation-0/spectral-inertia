"""Real-rooted Sturm–Habicht chains and finite spectral moment forms."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from .dual_oracle import (
    _poly_deriv,
    _poly_divmod,
    _poly_monic,
    _poly_sign_changes_nonzero,
    characteristic_polynomial,
    produce_pldl_certificate,
    verify_congruence_pldl_cert,
)
from .exact_qi import Qi, parse_strict_fraction, parse_strict_int, require_cert

Inertia = tuple[int, int, int]
Polynomial = tuple[Fraction, ...]


@dataclass(frozen=True)
class IntervalCount:
    """Counts in the open interval, plus the two excluded endpoint masses."""

    distinct: int
    total: int
    left: int
    right: int


@dataclass(frozen=True)
class SpectralCertificate:
    """The three Hankel forms use k rows, so the last required moment is m[2k]."""

    coefficients: Polynomial
    moments: tuple[Fraction, ...]  # starts with m[0] = n
    hankel: Inertia
    square: Inertia
    window: Inertia
    count: IntervalCount
    cauchy: Fraction
    rank_bound: Fraction
    variance: Fraction
    spread_lower_sq: Fraction
    spread_upper_sq: Fraction
    discriminant: Fraction

    @property
    def radius_sq(self) -> Fraction:
        """Squared Samuelson bound for deviation from the mean."""
        return (self.moments[0] - 1) * self.variance

    @property
    def extreme_lower_sq(self) -> Fraction:
        """Squared lower bound for each extreme's distance from the mean."""
        n = self.moments[0]
        return self.variance / (n - 1) if n > 1 else Fraction(0)

    @property
    def flat(self) -> bool:
        """Does adjoining degree k preserve the rank of the moment form?"""
        # A nonzero residual in projecting 1 onto t,...,t^k adds one dimension.
        return self.square[0] + (self.rank_bound < self.moments[0]) == self.hankel[0]


def _newton(p: Polynomial) -> list[Fraction]:
    n = len(p) - 1
    m = [Fraction(n)]
    for j in range(1, 2 * n + 1):
        total = j * p[j] if j <= n else Fraction(0)
        for h in range(1, min(n + 1, j)):
            total += p[h] * m[j - h]
        m.append(-total)
    return m


def _habicht(p: Polynomial) -> list[list[Fraction]]:
    """Nonzero signed subresultants of a monic, real-rooted polynomial and p'.

    Here the degrees fall by one until the gcd, even with multiple roots.
    The general defective-degree subresultant recurrence is unnecessary.
    """
    chain = [list(p), _poly_deriv(list(p))]
    while len(chain[-1]) > 1:
        u, v = chain[-2:]
        _, rem = _poly_divmod(u, v)
        if rem == [0]:
            break
        require_cert(len(rem) == len(v) - 1 and rem[0] < 0,
                     "HABICHT_DEGREE", "expected regular interlacing")
        scale = (v[0] / u[0]) ** 2
        chain.append([-scale * c for c in rem])
    return chain


def _eval(poly: list[Fraction], x: Fraction) -> Fraction:
    value = Fraction(0)
    for c in poly:
        value = value * x + c
    return value


def _variation(chain: list[list[Fraction]], x: Fraction, side: int) -> int:
    # The first nonzero Taylor coefficient gives the one-sided sign.
    signs = []
    for poly in chain:
        factor = 1
        while (value := _eval(poly, x)) == 0:
            factor *= side
            poly = _poly_deriv(poly)
        signs.append(factor * value)
    return _poly_sign_changes_nonzero(signs)


def _interval(p: Polynomial, a: Fraction, b: Fraction) -> tuple[IntervalCount, list[Fraction]]:
    distinct = total = left = right = 0
    leading = []
    while len(p) > 1:
        chain = _habicht(p)
        inside = _variation(chain, a, 1) - _variation(chain, b, -1)
        if not leading:
            distinct = inside
            leading = [poly[0] for poly in chain]
        total += inside
        left += _eval(chain[0], a) == 0
        right += _eval(chain[0], b) == 0
        # Each layer removes one copy of every remaining root.
        p = tuple(_poly_monic(chain[-1]))
    return IntervalCount(distinct, total, left, right), leading


def _gram_minors(m: list[Fraction], size: int, offset: int) -> list[Fraction]:
    """Successive positive leading determinants, starting with the empty one."""
    g = [[m[i + j + offset] for j in range(size)] for i in range(size)]
    minors = [Fraction(1)]
    for i in range(size):
        pivot = g[i][i]
        if not pivot:
            require_cert(all(g[j][h] == 0 for j in range(i, size) for h in range(i, size)),
                         "HANKEL_FLAT", "nonzero residual beyond a flat moment matrix")
            break
        require_cert(pivot > 0, "HANKEL_PSD", "negative Gram pivot")
        minors.append(minors[-1] * pivot)
        for j in range(i + 1, size):
            factor = g[j][i] / pivot
            for h in range(i + 1, size):
                g[j][h] -= factor * g[i][h]
    return minors


def _window_inertia(m: list[Fraction], k: int, a: Fraction, b: Fraction) -> Inertia:
    # Sylvester congruence handles isotropic rows and singular localizers.
    values = [Qi((a + b) * m[i + 1] - a * b * m[i] - m[i + 2]) for i in range(2*k - 1)]
    form = [values[i:i+k] for i in range(k)]
    proof = produce_pldl_certificate(form, native=True)
    return verify_congruence_pldl_cert(proof, strict_string_entries=False)


def spectral_certificate(matrix: Any, a: Any, b: Any, k: int | None = None) -> SpectralCertificate:
    """Analyze a Hermitian matrix over Q(i) on (a,b), using k-row moment bounds."""
    a, b = parse_strict_fraction(a), parse_strict_fraction(b)
    require_cert(a < b, "INTERVAL_ORDER", "expected a < b")
    p = characteristic_polynomial(matrix)
    n = len(p) - 1
    k = n if k is None else parse_strict_int(k, min_value=1, max_value=n)
    m = _newton(p)
    counts, leading = _interval(p, a, b)
    h = _gram_minors(m, n + 1, 0)
    require_cert(h == leading, "HABICHT_HANKEL", "principal coefficients disagree")
    d = len(h) - 1
    gram = _gram_minors(m, k, 2)
    r = len(gram) - 1
    residual = h[r + 1] / gram[r] if r < d else Fraction(0)
    bound = m[0] - residual

    full = _window_inertia(m, n, a, b)
    window = full if k == n else _window_inertia(m, k, a, b)
    require_cert(full[0] == counts.distinct and full[2] == n - d + (counts.left > 0) + (counts.right > 0),
                 "HERMITE_INTERVAL", "Sturm–Habicht and Hermite counts disagree")
    variance = m[2] / n - (m[1] / n) ** 2
    return SpectralCertificate(
        p, tuple(m[:2*k + 1]), (min(k, d), 0, max(0, k - d)), (r, 0, k - r),
        window, counts, m[1] ** 2 / m[2] if m[2] else Fraction(0), bound, variance,
        n**2 * variance / (n**2 // 4) if n > 1 else Fraction(0),
        2 * n * variance, h[n] if d == n else Fraction(0),
    )
