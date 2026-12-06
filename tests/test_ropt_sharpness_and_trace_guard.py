#!/usr/bin/env python3
"""Exact-Q regression tests for Theorem A1(3) sharpness and the tr(H) >= 0 boundary guard.

Zero bare asserts (-O invariant). Stdlib-only. Runs under -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

from fractions import Fraction
import math
import unittest


def r_opt_guarded(u: Fraction, t: Fraction, S: Fraction, b: int) -> Fraction:
    """Exact rational guarded scale-invariant envelope R_opt(u, t, S, b)."""
    if u <= 0 or u + t <= 0 or S <= 0:
        return Fraction(0)
    if b > 0 and t > 0 and t * (u + t) >= b * S:
        denom = S - (t * t) / b
        if denom <= 0:
            raise ValueError("Infeasible (u, t, S, b): S <= t^2 / b")
        return (u * u) / denom
    val = ((u + t) * (u + t)) / S - b
    return val if val > 0 else Fraction(0)


def ceil_frac(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


class TestRoptSharpnessAndTraceGuard(unittest.TestCase):
    def _check(self, cond: bool, msg: str) -> None:
        if not cond:
            self.fail(msg)

    def test_trace_sign_counterexample_neg_I3(self) -> None:
        # H = -I_3: P = 0, Q = -I_3 (u=0, t=-3, S=3, b=0) => true n_+(H)=0 while (tr H)^2 / ||H||_F^2 = 3.
        # Guarded R_opt MUST return 0, never 3.
        H_eigs = [Fraction(-1), Fraction(-1), Fraction(-1)]
        tr_H = sum(H_eigs, Fraction(0))
        frob_sq = sum((x * x for x in H_eigs), Fraction(0))
        n_pos = sum(1 for x in H_eigs if x > 0)
        unguarded = (tr_H * tr_H) / frob_sq
        self._check(n_pos == 0 and unguarded == Fraction(3), "Counterexample H=-I_3 arithmetic mismatch")
        self._check(r_opt_guarded(Fraction(0), tr_H, frob_sq, 0) == Fraction(0), "Guarded R_opt failed on H=-I_3")
        # Also test u > 0 with u + t < 0 (e.g., P = diag(1,0,0), Q = diag(-2,-2,-2))
        self._check(
            r_opt_guarded(Fraction(1), Fraction(-6), Fraction(9), 0) == Fraction(0),
            "Guarded R_opt failed on u > 0, u + t < 0",
        )

    def test_regime1_exact_diagonal_sharpness(self) -> None:
        # Regime 1: b=2, t=4, u=6, r=3 => S_2 = u^2/r = 12, S = t^2/b + S_2 = 8 + 12 = 20
        # Check Regime 1 condition: t*(u+t) = 40 >= 40 = b*S.
        u, t, b = Fraction(6), Fraction(4), 2
        S = (t * t) / b + (u * u) / 3
        ropt = r_opt_guarded(u, t, S, b)
        r_star = max(1, ceil_frac(ropt))
        self._check(ropt == Fraction(3) and r_star == 3, f"Expected R_opt=3, got {ropt}")
        # Explicit diagonal realization: P = 0_2 (+) (u/3) I_3, Q = (t/2) I_2 (+) 0_3
        P_diag = [Fraction(0), Fraction(0), u / 3, u / 3, u / 3]
        Q_diag = [t / 2, t / 2, Fraction(0), Fraction(0), Fraction(0)]
        H_diag = [p + q for p, q in zip(P_diag, Q_diag)]
        self._check(sum(P_diag) == u and sum(Q_diag) == t, "Trace mismatch")
        self._check(sum(x * x for x in H_diag) == S, "Frobenius norm mismatch")
        self._check(sum(1 for p in P_diag if p > 0) == r_star, "Rank P != r*")
        self._check(sum(1 for q in Q_diag if q > 0) <= b, "n_+(Q) > b")

    def test_regime2_subcase_rt_le_bu_sharpness(self) -> None:
        # Regime 2 with rt <= bu: b=2, u=6, t=1, r=2 => (u+t)^2/(b+r) = 49/4 = 12.25
        # Check Regime 2: t*(u+t) = 7 < 24.5 = b*S; and r*t = 2 <= 12 = b*u.
        u, t, b, r = Fraction(6), Fraction(1), 2, 2
        S = ((u + t) * (u + t)) / (b + r)
        ropt = r_opt_guarded(u, t, S, b)
        r_star = max(1, ceil_frac(ropt))
        self._check(ropt == Fraction(2) and r_star == 2, f"Expected R_opt=2, got {ropt}")
        beta = (b * u - r * t) / (r * (b + r))
        alpha = (u + t) / (b + r)
        self._check(alpha > 0 and beta >= 0, "Invalid alpha/beta")
        P_diag = [Fraction(0)] * b + [u / r] * r
        Q_diag = [alpha] * b + [-beta] * r
        H_diag = [p + q for p, q in zip(P_diag, Q_diag)]
        self._check(sum(P_diag) == u and sum(Q_diag) == t, "Regime 2 trace mismatch")
        self._check(sum(x * x for x in H_diag) == S, "Regime 2 Frobenius norm mismatch")
        self._check(sum(1 for p in P_diag if p > 0) == r_star, "Regime 2 rank mismatch")
        self._check(sum(1 for q in Q_diag if q > 0) <= b, "Regime 2 n_+(Q) > b")

    def test_regime2_subcase_rt_gt_bu_crossover_sharpness(self) -> None:
        # Regime 2 crossover where r = ceil((u+t)^2/S - b) > b*u/t:
        # b=1, u=3/2, t=1 => b*u/t = 3/2; Regime 2 is S > t*(u+t)/b = 5/2.
        # Take S = 13/5 = 2.6: (u+t)^2/S - b = (25/4)/(13/5) - 1 = 125/52 - 1 = 73/52 => r* = 2 > 3/2!
        # Algebraic identity guarantees t^2/b + u^2/r* = 1 + 9/8 = 17/8 = 2.125 < 5/2 < 13/5 = S!
        b = 1
        u = Fraction(3, 2)
        t = Fraction(1)
        S = Fraction(13, 5)
        self._check(t * (u + t) < b * S, "Not in Regime 2")
        ropt = r_opt_guarded(u, t, S, b)
        r_star = max(1, ceil_frac(ropt))
        self._check(r_star == 2 and r_star * t > b * u, "Not in rt > bu crossover subcase")
        base_S = (t * t) / b + (u * u) / r_star
        self._check(base_S <= (t * (u + t)) / b < S, "Crossover algebraic bound failed")
        # Construct explicit real realization with mu > 0 solving ((t+mu)^2/b + mu^2) + u^2/r* = S
        # For b=1: (1+mu)^2 + mu^2 = 2 mu^2 + 2 mu + 1 = S - u^2/2 = 13/5 - 9/8 = 59/40
        # => 2 mu^2 + 2 mu - 19/40 = 0 => disc = 4 + 38/5 = 58/5 > 0 => unique positive root mu > 0.
        rhs_rem = S - (u * u) / r_star - (t * t) / b
        self._check(rhs_rem > 0, "Remaining norm budget must be strictly positive")
        # Verify exact positive quadratic root existence (a*mu^2 + b_c*mu - rhs_rem = 0, a = 1 + 1/b > 0)
        a_q = Fraction(1) + Fraction(1, b)
        b_q = (2 * t) / b
        disc = b_q * b_q + 4 * a_q * rhs_rem
        self._check(disc > b_q * b_q, "Positive mu existence failed")
        mu_f = (-float(b_q) + math.sqrt(float(disc))) / (2.0 * float(a_q))
        self._check(mu_f > 0.0, "mu not positive")
        achieved_S = (float(t) + mu_f) ** 2 / b + mu_f ** 2 + float(u * u) / r_star
        self._check(abs(achieved_S - float(S)) < 1e-12, f"Achieved S {achieved_S} != {float(S)}")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestRoptSharpnessAndTraceGuard)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
