"""Canonical, self-contained records for the independent spectral checkers."""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Iterable, Sequence

from .box_certifier import MultiPoly, PolyMatrix
from .exact_qi import (
    Qi, parse_hermitian_matrix, parse_strict_fraction, parse_strict_int, require_cert,
)
from .hermite import SpectralCertificate, spectral_certificate
from .schur_box import SchurCertificate, schur_certificate

MAX_BYTES = 65536
_LIMIT = (1 << 127) - 1


def _bounded(value: Fraction) -> Fraction:
    require_cert(abs(value.numerator) <= _LIMIT and value.denominator <= _LIMIT,
                 "RECORD_RANGE", "number exceeds record range")
    return value


def _encode(tag: str, values: Iterable[int | Fraction]) -> bytes:
    fields = (str(_bounded(parse_strict_fraction(v))) for v in values)
    data = (tag + " " + " ".join(fields) + "\n").encode("ascii")
    require_cert(len(data) <= MAX_BYTES, "RECORD_LENGTH", "record too large")
    return data


def _spectral_claims(s: SpectralCertificate) -> Iterable[int | Fraction]:
    yield from s.coefficients[1:]
    yield from s.moments[1:]
    yield from s.hankel
    yield from s.square
    yield from s.window
    yield from (s.count.distinct, s.count.total, s.count.left, s.count.right)
    yield from (s.cauchy, s.rank_bound, s.variance, s.spread_lower_sq, s.spread_upper_sq, s.discriminant)


def _box_claims(s: SchurCertificate) -> Iterable[int | Fraction]:
    for pair in s.extrema:
        yield from pair
    for triple in s.inertias:
        yield from triple


def spectrum_record(matrix: Any, a: Any, b: Any, k: int | None = None) -> bytes:
    """Produce a spectral record using the portable dimension limits."""
    mat = parse_hermitian_matrix(matrix, max_dim=6)
    a, b = parse_strict_fraction(a), parse_strict_fraction(b)
    s = spectral_certificate(mat, a, b, k)
    entries = [v for row in mat for z in row for v in (z.re, z.im)]
    return _encode("S", [len(mat), sum(s.hankel), a, b, *entries, *_spectral_claims(s)])


def box_record(matrix: PolyMatrix, bounds: Sequence[tuple[Fraction | int, Fraction | int]],
               wall: Fraction | int | None = None) -> bytes:
    """Produce a scalar-pivot box or crossing record."""
    n = parse_strict_int(matrix.dim, min_value=2, max_value=4)
    m = parse_strict_int(matrix.n_vars, min_value=1, max_value=2)
    s = schur_certificate(matrix, bounds, wall)
    values = [n, m, int(wall is not None), 0 if wall is None else wall]
    for lo, hi in bounds:
        values.extend((lo, hi))
    for row in matrix.entries:
        for p in row:
            values.append(len(p.terms))
            for exps, z in sorted(p.terms.items()):
                require_cert(max(exps) <= 2 and not z.is_zero(), "RECORD_TERM", "unsupported term")
                values.extend((*exps, z.re, z.im))
    return _encode("B", [*values, *_box_claims(s)])


class _Reader:
    def __init__(self, data: bytes):
        require_cert(type(data) is bytes and 1 < len(data) <= MAX_BYTES,
                     "RECORD_LENGTH", "expected one bounded byte string")
        require_cert(data.isascii() and data.endswith(b"\n"), "RECORD_SYNTAX", "expected ASCII and LF")
        self.fields = iter(data[:-1].decode("ascii").split(" "))
        self.tag = next(self.fields)

    def rational(self) -> Fraction:
        token = next(self.fields, "")
        require_cert(0 < len(token) <= 80, "RECORD_TOKEN", "missing or oversized number")
        return _bounded(parse_strict_fraction(token))

    def integer(self, lo: int, hi: int) -> int:
        q = self.rational()
        require_cert(q.denominator == 1 and lo <= q <= hi, "RECORD_INDEX", "invalid integer")
        return q.numerator

    def complex_pair(self) -> Qi:
        return Qi(self.rational(), self.rational())

    def spectrum(self) -> SpectralCertificate:
        n = self.integer(1, 6)
        k = self.integer(1, n)
        a, b = self.rational(), self.rational()
        mat = [[self.complex_pair() for _ in range(n)] for _ in range(n)]
        return spectral_certificate(mat, a, b, k)

    def polynomial(self, m: int) -> MultiPoly:
        terms = {}
        previous = ()
        for _ in range(self.integer(0, 3**m)):
            exp = tuple(self.integer(0, 2) for _ in range(m))
            require_cert(exp > previous, "RECORD_ORDER", "monomials must be strictly increasing")
            z = self.complex_pair()
            require_cert(not z.is_zero(), "RECORD_ZERO", "omit zero terms")
            terms[exp] = z
            previous = exp
        return MultiPoly(m, terms)

    def box(self) -> SchurCertificate:
        n, m = self.integer(2, 4), self.integer(1, 2)
        crossing, wall = self.integer(0, 1), self.rational()
        require_cert(crossing or wall == 0, "RECORD_WALL", "unused wall must be zero")
        bounds = [(self.rational(), self.rational()) for _ in range(m)]
        mat = PolyMatrix(m, [[self.polynomial(m) for _ in range(n)] for _ in range(n)])
        return schur_certificate(mat, bounds, wall if crossing else None)


def verify_record(data: bytes) -> None:
    """Recompute every claim from the embedded problem, raising CertError on refusal."""
    reader = _Reader(data)
    require_cert(reader.tag in ("S", "B"), "RECORD_TAG", "unknown record type")
    claims = _spectral_claims(reader.spectrum()) if reader.tag == "S" else _box_claims(reader.box())
    for i, value in enumerate(claims):
        require_cert(reader.rational() == value, "RECORD_CLAIM", f"wrong claim at position {i}")
    require_cert(next(reader.fields, None) is None, "RECORD_EXTRA", "unexpected trailing data")
