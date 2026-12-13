"""Exact identities, minimal indistinguishable spectra and sharpness tests."""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod
import random
import unittest

from spectral_inertia import (
    CertError, IntervalCount, R_hankel4_exact, R_hankel6_exact, cayley_unitary, cmat_dagger, cmat_mul,
    certify_noise_annihilating_quartic, characteristic_polynomial, find_noise_quartic_witness,
    parse_hermitian_matrix, spectral_certificate, spectrum_record, verify_record,
)
from spectral_inertia.examples.cycles import cycle_pair
from spectral_inertia.hermite import _habicht


def diagonal(values):
    return [[x if i == j else 0 for j in range(len(values))] for i, x in enumerate(values)]


class TestHermite(unittest.TestCase):
    def test_irrational_roots_and_exact_signed_subresultants(self):
        matrix = [[0, (1, 1)], [(1, -1), 0]]
        s = spectral_certificate(matrix, F(7, 5), F(10, 7))
        self.assertEqual(s.coefficients, (1, 0, -2))
        self.assertEqual(s.count, IntervalCount(1, 1, 0, 0))
        self.assertEqual(s.discriminant, 8)
        self.assertEqual(s.window, (1, 1, 0))
        self.assertEqual(s.cauchy, 0)
        self.assertEqual(s.rank_bound, 2)
        self.assertEqual(spectral_certificate(matrix, -1, 1).count.total, 0)
        m = {1: 0, 2: 4, 3: 0, 4: 8, 5: 0, 6: 16}
        self.assertEqual(R_hankel4_exact(*list(m.values())[:4])["exact_bound"], 0)
        self.assertEqual(R_hankel6_exact({j: F(x) for j, x in m.items()})["exact_bound"], 0)
        self.assertEqual(spectral_certificate(matrix, 0, 2, 1).window[0], 0)
        self.assertEqual(spectral_certificate(matrix, 0, 2, 2).window[0], 1)
        # One-sided signs at a zero of the derivative and a root of p.
        p = characteristic_polynomial(diagonal((-1, 0, 1)))
        self.assertEqual(_habicht(p), [[1, 0, -1, 0], [3, 0, -1], [6, 0], [4]])
        self.assertEqual(spectral_certificate(matrix, 0, 2).count.total, 1)
        self.assertEqual(spectral_certificate([[0]], F(-1, 10**5000), F(1, 10**5000)).count.total, 1)

    def test_all_small_multisets(self):
        for n in range(1, 6):
            for values in combinations_with_replacement((-2, -1, 0, 1, 2), n):
                s = spectral_certificate(diagonal(values), -1, 2)
                support = set(values)
                interior = [t for t in values if -1 < t < 2]
                self.assertEqual(s.count, IntervalCount(len(set(interior)), len(interior),
                                                        values.count(-1), values.count(2)))
                self.assertEqual(s.moments[1:], tuple(sum(x**r for x in values) for r in range(1, 2*n+1)))
                self.assertEqual(s.hankel, (len(support), 0, n-len(support)))
                self.assertEqual(s.square[0], len(support - {0}))
                self.assertEqual(s.rank_bound, n - values.count(0))
                self.assertTrue(s.flat)
                self.assertEqual(s.discriminant, prod((v-w)**2 for j, v in enumerate(values) for w in values[:j]))
                spread = (values[-1] - values[0])**2
                self.assertLessEqual(s.spread_lower_sq, spread)
                self.assertLessEqual(spread, s.spread_upper_sq)
                for x in (values[0], values[-1]):
                    dev = (x - F(sum(values), n))**2
                    self.assertLessEqual(s.extreme_lower_sq, dev)
                    self.assertLessEqual(dev, s.radius_sq)

    def test_sharp_spread_and_radius(self):
        for n in range(2, 9):
            balanced = [1]*(n//2) + [-1]*(n-n//2)
            self.assertEqual(spectral_certificate(diagonal(balanced), -1, 1).spread_lower_sq, 4)
            extremes = [-1, 1] + [0]*(n-2)
            self.assertEqual(spectral_certificate(diagonal(extremes), -1, 1).spread_upper_sq, 4)
            peak = [n-1] + [-1]*(n-1)
            s = spectral_certificate(diagonal(peak), 0, n)
            self.assertEqual((s.extreme_lower_sq, s.radius_sq), (1, (n-1)**2))

    def test_unitary_invariance_and_congruence_pivots(self):
        rng = random.Random(561)
        for values in ((-1, 0, 1), (0, 0, 1, 1, 3), (-3, -3, -1, 0, 0, 1)):
            base = parse_hermitian_matrix(diagonal(values))
            u = cayley_unitary(len(values), rng)
            mat = cmat_mul(cmat_mul(u, base), cmat_dagger(u))
            self.assertTrue(any(z.im for row in mat for z in row))
            for k in range(1, len(values)+1):
                self.assertEqual(spectral_certificate(mat, -2, F(1, 3), k),
                                 spectral_certificate(base, -2, F(1, 3), k))

    def test_cycle_threshold_and_gap(self):
        for n in range(3, 11):
            k = (n+1)//2
            periodic, twisted = cycle_pair(n)
            endpoint = F(12, n*n)
            a, b = (spectral_certificate(m, 0, endpoint, k) for m in (periodic, twisted))
            self.assertEqual(a.moments[:n], b.moments[:n])
            self.assertEqual(a.coefficients[:-1], b.coefficients[:-1])
            self.assertEqual((a.coefficients[-1], b.coefficients[-1]), (0, (-1)**n * 4))
            self.assertEqual(b.moments[n] - a.moments[n], -n * (-1)**n * 4)
            self.assertEqual((a.rank_bound, b.rank_bound), (n-1, n))
            self.assertEqual((a.window[0], b.window[0]), (0, 1))
            self.assertEqual((a.count.total, b.count.total), (0, 2))
            self.assertEqual((a.flat, b.flat), (n % 2 == 1, True))
            for j in range(1, k):
                for matrix in (periodic, twisted):
                    low = spectral_certificate(matrix, 0, endpoint, j)
                    self.assertEqual(low.rank_bound, F(2*j*n, 2*j+1))
                    self.assertEqual(low.window[0], 0)
            if n == 5:
                self.assertEqual(R_hankel4_exact(*b.moments[1:5])["exact_bound"], 4)
                self.assertEqual(b.rank_bound, 5)

    def test_indefinite_matching_pair(self):
        a, b = (spectral_certificate(diagonal(t), 2, 6) for t in ((-7, 0, 7), (-8, 3, 5)))
        self.assertEqual(a.moments[:3], b.moments[:3])
        self.assertEqual(a.cauchy, 0)
        self.assertEqual((a.rank_bound, b.rank_bound), (2, 3))
        self.assertEqual((a.window[0], b.window[0]), (0, 2))

    def test_exact_noise_peak(self):
        tau = F(1, 3)
        for values in ((-tau, 1, 4), (-2, 0, 1), (0, -tau)):
            m = {k: sum(F(x)**k for x in values) for k in range(1, 5)}
            optimum = find_noise_quartic_witness(m, 0, tau)
            u = sum(x*(x+tau)**2 for x in values)
            v = sum(x*x*(x+tau)**2 for x in values)
            if u > 0:
                self.assertEqual(F(optimum["x0"]), v/u)
                self.assertEqual(F(optimum["tr_phi_H"]), u**4 / (v*(v+tau*u)**2))
            else:
                self.assertEqual(optimum["exact_bound"], 0)
            for x in (F(1, 100), F(1), F(4), F(10**40)):
                candidate = certify_noise_annihilating_quartic(m, 0, x, tau)
                self.assertLessEqual(candidate["exact_bound"], optimum["exact_bound"])

    def test_fail_closed(self):
        for a, b, k in ((0, 0, 1), (1, -1, 1), (False, 2, 1), (0, 1, True),
                        (0, 1, 0), (0, 1, 2), ("1/1", 2, 1)):
            with self.assertRaises(CertError):
                spectral_certificate([[1]], a, b, k)
        for mat in ([], [[1, 2]], [[1, (1, 2)], [(1, 2), 3]], [[(1, 1)]]):
            with self.assertRaises(CertError):
                characteristic_polynomial(mat)
        with self.assertRaises(CertError):
            spectrum_record([[1 << 128]], 0, 1)
        with self.assertRaises(CertError):
            verify_record(None)
