"""Exact continuous-box certificates and crossing obstructions."""

from fractions import Fraction
from itertools import product
import unittest

from spectral_inertia import (
    CertError,
    MultiPoly,
    PolyMatrix,
    Qi,
    certify_hermitian_box,
    cmat_mul,
    oracle_faddeev_descartes_sturm,
)
from spectral_inertia.schur_box import schur_certificate


I = Qi(Fraction(0), Fraction(1))
HALF = Fraction(1, 2)


class TestSchurBox(unittest.TestCase):
    def test_wide_coupling_cancels_symbolically(self):
        x, y = MultiPoly.var(2, 0), MultiPoly.var(2, 1)
        z = x + I * y
        matrix = PolyMatrix(2, [[MultiPoly.const(2, 1), z], [z.conj(), 1 + x*x + y*y]])
        bounds = [(-10, 10)] * 2
        old = certify_hermitian_box(matrix, bounds, max_depth=0)
        self.assertEqual(old.status, "UNRESOLVED_SUBBOXES")
        proof = schur_certificate(matrix, bounds)
        self.assertEqual(proof.extrema, ((1, 1), (1, 1)))
        self.assertEqual(proof.inertias, ((2, 0, 0),))

    def test_indefinite_nonconstant_determinant(self):
        x, y = MultiPoly.var(2, 0), MultiPoly.var(2, 1)
        z, zero, one = x + I * y, MultiPoly(2), MultiPoly.const(2, 1)
        matrix = PolyMatrix(2, [
            [one, z, zero],
            [z.conj(), x*x + y*y - 1, I * y],
            [zero, -I * y, 2 + x*x],
        ])
        # The final determinant is -(2+x^2+y^2).
        for size in (1, 2, 3):
            proof = schur_certificate(matrix, [(0, 1)] * 2, block_size=size)
            self.assertEqual(proof.extrema, ((1, 1), (-1, -1), (-4, -2))[size - 1:])
            self.assertEqual(proof.inertias, ((2, 1, 0),))

    def test_transverse_sheet_and_boundary(self):
        x, y = MultiPoly.var(2, 0), MultiPoly.var(2, 1)
        z, one = x + I * y, MultiPoly.const(2, 1)
        d = x*x + y*y + (x - HALF) * (1 + y*y)
        matrix = PolyMatrix(2, [[one, z], [z.conj(), d]])
        for span in [(0, 1), (0, HALF), (HALF, 1)]:
            proof = schur_certificate(matrix, [span, (0, 1)], HALF)
            self.assertEqual(proof.extrema, ((1, 1), (1, 2)))
            self.assertEqual(proof.inertias, ((1, 1, 0), (1, 0, 1), (2, 0, 0)))
            with self.assertRaises(CertError):
                schur_certificate(matrix, [span, (0, 1)])
        for y0 in (Fraction(0), Fraction(2, 3), Fraction(1)):
            point = (HALF, y0)
            kernel = [[-z.eval_point(point)], [Qi(Fraction(1))]]
            self.assertTrue(all(row[0].is_zero() for row in cmat_mul(matrix.eval_point(point), kernel)))

    def test_zero_diagonal_block_and_downward_crossing(self):
        x, y, t = (MultiPoly.var(3, k) for k in range(3))
        zero, one, unit = MultiPoly(3), MultiPoly.const(3, 1), MultiPoly.const(3, I)
        z = x + I * y
        # A is its own inverse, B* A B = 2y. S = -x(1+t^2).
        matrix = PolyMatrix(3, [
            [zero, unit, z],
            [-unit, zero, one],
            [z.conj(), one, 2*y - x*(1 + t*t)],
        ])
        bounds = [(-1, 1), (0, 1), (0, 1)]
        with self.assertRaises(CertError):
            schur_certificate(matrix, bounds, wall=0)
        proof = schur_certificate(matrix, bounds, wall=0, block_size=2)
        self.assertEqual(proof.extrema, ((-1, -1), (1, 2)))
        self.assertEqual(proof.inertias, ((2, 1, 0), (1, 1, 1), (1, 2, 0)))
        for j, x0 in enumerate((-HALF, Fraction(0), HALF)):
            for y0, t0 in product((Fraction(0), HALF, Fraction(1)), repeat=2):
                point = matrix.eval_point((x0, y0, t0))
                self.assertEqual(oracle_faddeev_descartes_sturm(point)["inertia"], proof.inertias[j])

    def test_invisible_remainder_tangency_and_interior_zero(self):
        x, y = MultiPoly.var(2, 0), MultiPoly.var(2, 1)
        bounds = [(0, 1)] * 2
        # The proposed wall passes through every corner and midpoint
        # of its parameter interval, but fails as a polynomial identity.
        wrong = x - HALF + y * (y - HALF) * (y - 1)
        cases = [(wrong, HALF), ((x - HALF) * (x - HALF), HALF),
                 ((x - HALF) * (x - HALF) - Fraction(1, 16), None)]
        for p, wall in cases:
            with self.assertRaises(CertError):
                schur_certificate(PolyMatrix(2, [[p]]), bounds, wall)
        proof = schur_certificate(PolyMatrix(2, [[HALF - x]]), bounds, HALF)
        self.assertEqual(proof.inertias, ((1, 0, 0), (0, 0, 1), (0, 1, 0)))

    def test_malformed_box_and_mutated_polynomial(self):
        x = MultiPoly.var(1, 0)
        matrix = PolyMatrix(1, [[1 + x]])
        for bad in ([], [(0, 1)] * 2, [(0, 1, 2)], [(0, 0)], [(1, 0)], [(False, 1)]):
            with self.assertRaises(CertError):
                schur_certificate(matrix, bad)
        for bad in (False, 0, 2):
            with self.assertRaises(CertError):
                schur_certificate(matrix, [(0, 1)], block_size=bad)
        with self.assertRaises(CertError):
            schur_certificate(matrix, [(0, 1)], wall=-1)
        matrix.entries[0][0] = 1 + I * x
        with self.assertRaises(CertError):
            schur_certificate(matrix, [(-1, 1)])
        matrix.entries[0][0] = MultiPoly(1, {(-1,): Qi(Fraction(1))})
        with self.assertRaises(CertError):
            schur_certificate(matrix, [(1, 2)])
