"""Bernstein certificates for polynomial Hermitian Schur complements."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterator, Sequence

from .box_certifier import MultiPoly, PolyMatrix, QInterval, bernstein_enclosure
from .dual_oracle import oracle_faddeev_descartes_sturm
from .exact_qi import Qi, parse_strict_fraction, parse_strict_int, require_cert


@dataclass(frozen=True)
class SchurCertificate:
    """Bernstein coefficient ranges and inertia triples in (+, -, 0) order."""

    extrema: tuple[tuple[Fraction, Fraction], ...]
    inertias: tuple[tuple[int, int, int], ...]


def _leading_minors(matrix: PolyMatrix) -> Iterator[MultiPoly]:
    """Border a characteristic polynomial one row and column at a time.

    For new column (u,d), p_new(t) = (t-d)p(t) - u* adj(tI-A) u.
    With p(t) monic and coefficients c_j in descending order, the
    coefficients of adj(tI-A)u satisfy v_0=u, v_j=A v_{j-1}+c_j u.
    This works even if intermediate leading blocks are singular.
    """
    zero = MultiPoly(matrix.n_vars)
    p = [MultiPoly.const(matrix.n_vars, 1)]

    def dot(row: list[MultiPoly], vector: list[MultiPoly]) -> MultiPoly:
        return sum((a * b for a, b in zip(row, vector)), zero)

    for k, row in enumerate(matrix.entries):
        q = p + [zero]
        for j, c in enumerate(p):
            q[j + 1] -= row[k] * c
        leading = matrix.entries[:k]
        u = [r[k] for r in leading]
        v = u
        for j in range(k):
            q[j + 2] -= dot(row, v)
            if j + 1 < k:
                v = [dot(r, v) + p[j + 1] * b for r, b in zip(leading, u)]
        p = q
        yield -p[-1] if k % 2 == 0 else p[-1]


def _divide_wall(poly: MultiPoly, wall: Fraction) -> MultiPoly:
    """Synthetic division by x_0 - wall over the other parameter variables."""
    coefficients: dict[tuple[int, ...], dict[int, Qi]] = {}
    for (degree, *rest), c in poly.terms.items():
        coefficients.setdefault(tuple(rest), {})[degree] = c
    quotient = {}
    z, w = Qi(Fraction(0)), Qi(wall)
    for rest, terms in coefficients.items():
        carry = z
        for j in range(max(terms), 0, -1):
            carry = terms.get(j, z) + w * carry
            quotient[(j - 1,) + rest] = carry
        require_cert((terms.get(0, z) + w * carry).is_zero(),
                     "SCHUR_WALL_REMAINDER", "determinant does not vanish on the entire wall")
    return MultiPoly(poly.n_vars, quotient)


def _validate(matrix: PolyMatrix) -> None:
    # Both the polynomial dictionaries and the matrix rows are mutable.
    require_cert(isinstance(matrix, PolyMatrix), "SCHUR_MATRIX", "expected a polynomial matrix")
    m = parse_strict_int(matrix.n_vars, min_value=1)
    for row in matrix.entries:
        for p in row:
            require_cert(isinstance(p, MultiPoly), "SCHUR_ENTRY", "expected a polynomial")
            for exp, value in p.terms.items():
                require_cert(isinstance(exp, tuple) and len(exp) == m and
                             all(type(k) is int and k >= 0 for k in exp),
                             "SCHUR_EXPONENT", "invalid monomial exponent")
                require_cert(isinstance(value, Qi), "SCHUR_COEFFICIENT", "expected a Gaussian rational")
    PolyMatrix(m, matrix.entries)  # Recheck shape and symbolic Hermitianity.


def schur_certificate(
    matrix: PolyMatrix,
    bounds: Sequence[tuple[Fraction | int, Fraction | int]],
    wall: Fraction | int | None = None,
    block_size: int = 1,
) -> SchurCertificate:
    """Certify the whole closed box or a simple crossing at x_0 = wall.

    The extrema are for successive leading determinants starting at
    block_size. With a wall, the last pair bounds det(M)/(x_0-wall).
    Return one inertia in the uniform case or the left, wall and right
    inertias in the crossing case. At an endpoint the exterior triple
    describes the polynomial continuation sufficiently near that face.

    A larger initial block can bypass singular smaller pivots. Invalid
    inputs and inconclusive Bernstein tests raise CertError.
    """
    _validate(matrix)
    n = matrix.dim
    s = parse_strict_int(block_size, min_value=1, max_value=n)
    require_cert(isinstance(bounds, (tuple, list)) and len(bounds) == matrix.n_vars,
                 "SCHUR_BOX", "one interval is required per parameter")
    box = []
    for pair in bounds:
        require_cert(isinstance(pair, (tuple, list)) and len(pair) == 2,
                     "SCHUR_INTERVAL", "expected two rational endpoints")
        lo, hi = map(parse_strict_fraction, pair)
        require_cert(lo < hi, "SCHUR_INTERVAL", "box intervals must have positive width")
        box.append(QInterval(lo, hi))
    if wall is not None:
        wall = parse_strict_fraction(wall)
        require_cert(box[0].lo <= wall <= box[0].hi, "SCHUR_WALL_RANGE", "wall outside box")
        require_cert(s < n or n == 1, "SCHUR_BLOCK", "crossing needs a final scalar pivot")

    extrema = []
    signs = []
    for k, det in enumerate(_leading_minors(matrix), 1):
        if k < s:
            continue
        if k == n and wall is not None:
            det = _divide_wall(det, wall)
        require_cert(all(c.is_real() for c in det.terms.values()),
                     "SCHUR_NONREAL", "nonreal leading determinant")
        hull = bernstein_enclosure({e: c.re for e, c in det.terms.items()}, box)
        require_cert(not hull.contains_zero(), "SCHUR_INCONCLUSIVE",
                     f"Bernstein hull at order {k} does not exclude zero")
        extrema.append((hull.lo, hull.hi))
        signs.append(1 if hull.lo > 0 else -1)

    pos = neg = 0
    previous = 1  # determinant of the empty block
    if s > 1:
        # det(A) is nonzero on the connected box, so one exact point suffices.
        anchor = matrix.eval_point(tuple(iv.mid() for iv in box))
        block = [row[:s] for row in anchor[:s]]
        pos, neg, null = oracle_faddeev_descartes_sturm(block, max_dim=s)["inertia"]
        previous = signs.pop(0)
        require_cert(null == 0 and previous == (-1) ** neg,
                     "SCHUR_ANCHOR", "anchor inertia disagrees with block determinant")

    final = signs.pop() if wall is not None else None
    for sign in signs:
        # The scalar Schur complement is the ratio of consecutive minors.
        if sign == previous:
            pos += 1
        else:
            neg += 1
        previous = sign
    if final is None:
        return SchurCertificate(tuple(extrema), ((pos, neg, 0),))

    # The final ratio used the quotient. Its sign is the right-side sign.
    positive, negative = (pos + 1, neg, 0), (pos, neg + 1, 0)
    left, right = (negative, positive) if final == previous else (positive, negative)
    return SchurCertificate(tuple(extrema), (left, (pos, neg, 1), right))
