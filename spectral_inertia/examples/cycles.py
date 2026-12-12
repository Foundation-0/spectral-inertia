"""Moment-matched positive semidefinite matrices with different ranks."""

from fractions import Fraction

from ..exact_qi import CMat, ONE, Qi, cmat_zeros, parse_strict_int


def cycle_pair(n: int) -> tuple[CMat, CMat]:
    """Return periodic and antiperiodic Laplacians in a Gaussian unitary basis."""
    n = parse_strict_int(n, min_value=3, max_value=64)
    phase = [Qi(Fraction(0), Fraction(1))] + [ONE] * (n - 1)
    periodic = cmat_zeros(n, n)
    for j in range(n):
        k = (j + 1) % n
        periodic[j][j] = Qi(Fraction(2))
        periodic[j][k] = -phase[j] * phase[k].conj()
        periodic[k][j] = periodic[j][k].conj()
    twisted = [row[:] for row in periodic]
    twisted[-1][0] = -periodic[-1][0]
    twisted[0][-1] = -periodic[0][-1]
    return periodic, twisted
