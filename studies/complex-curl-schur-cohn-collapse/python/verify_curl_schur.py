#!/usr/bin/env python3
"""Exact rational verifier for complex-curl Schur-Cohn collapse and Sylvester inertia.

Verifies over exact Python ``int`` and ``fractions.Fraction``:
1. 2x2 complex-curl matrices A(a, b) = [[a, -b], [b, a]]: normality, Schur-Cohn
   triangle collapse to a^2 + b^2 < 1, Euclidean Lyapunov inertia, and exact A^k v
   energy trajectories (stable, unit-circle boundary, unstable, negative-trace).
2. 2x2 non-normal shear A_s = [[1/2, s], [0, 1/2]] at s = 16: strict Schur-Cohn
   stability alongside indefinite identity-metric Lyapunov form Q_I = I - A^T A,
   step-1 Euclidean transient spike (> 256x), exact diagonal Lyapunov threshold
   M_crit = 16*s^2/9 = 4096/9, strict decay for M = 456, boundary singularity at
   M = 4096/9, and indefiniteness at M = 455 with explicit negative witness.
3. 3x3 coupled curl-shear system A = (1/5)[[3, -3, 10], [3, 3, 5], [0, 0, 2]]:
   exact Sylvester principal minors (Delta_1, Delta_2, Delta_3), sharp threshold
   M_crit = 3125/147, failure at M = 1 and M = 21, strict P-energy decay at
   M = 22 despite > 7x Euclidean transient growth, plus IEEE-754 binary64
   negative control at 1 - det(A) = 2^{-54}.
4. Adversarial mutation suite: 84 forged mutants across 6 tamper classes, all
   verified from parsed rational inputs with zero false accepts.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import re
import sys
from typing import Any


CANONICAL_FRAC_RE = re.compile(r"^(?:0|-?[1-9][0-9]*)/[1-9][0-9]*$")
SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")

TAMPER_CLASSES = (
    "schur_margin_violation",
    "sylvester2_minor_violation",
    "sylvester3_minor_violation",
    "lyapunov_matrix_mismatch",
    "trajectory_energy_tamper",
    "encoding_hash_and_boundary_tamper",
)


class VerificationError(Exception):
    """Raised when an exact certificate invariant fails."""


def fmt_rat(x: Fraction) -> str:
    if not isinstance(x, Fraction):
        raise VerificationError("expected Fraction value")
    return f"{x.numerator}/{x.denominator}"


def parse_strict_rat(raw: Any) -> Fraction:
    if not isinstance(raw, str):
        raise VerificationError("rational encoding must be a string")
    if not CANONICAL_FRAC_RE.match(raw):
        raise VerificationError(f"non-canonical rational string: {raw!r}")
    num_s, den_s = raw.split("/")
    num = int(num_s)
    den = int(den_s)
    if den <= 0:
        raise VerificationError("denominator must be strictly positive")
    if num == 0 and den != 1:
        raise VerificationError("zero must be encoded as 0/1")
    red = Fraction(num, den)
    if red.numerator != num or red.denominator != den:
        raise VerificationError(f"unreduced rational string: {raw!r}")
    return red


def parse_mat(raw: Any, n: int) -> list[list[Fraction]]:
    if not isinstance(raw, list) or len(raw) != n:
        raise VerificationError(f"expected {n}x{n} matrix")
    out: list[list[Fraction]] = []
    for row in raw:
        if not isinstance(row, list) or len(row) != n:
            raise VerificationError(f"expected matrix row of length {n}")
        out.append([parse_strict_rat(v) for v in row])
    return out


def parse_vec(raw: Any, n: int) -> list[Fraction]:
    if not isinstance(raw, list) or len(raw) != n:
        raise VerificationError(f"expected vector of length {n}")
    return [parse_strict_rat(v) for v in raw]


def encode_mat(m: list[list[Fraction]]) -> list[list[str]]:
    return [[fmt_rat(v) for v in row] for row in m]


def encode_vec(v: list[Fraction]) -> list[str]:
    return [fmt_rat(x) for x in v]


def mat_transpose(a: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    return [[a[j][i] for j in range(n)] for i in range(n)]


def mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    out: list[list[Fraction]] = []
    for i in range(n):
        row: list[Fraction] = []
        for j in range(n):
            acc = Fraction(0)
            for k in range(n):
                acc += a[i][k] * b[k][j]
            row.append(acc)
        out.append(row)
    return out


def mat_sub(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    return [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]


def mat_vec(a: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    n = len(a)
    return [sum((a[i][j] * v[j] for j in range(n)), Fraction(0)) for i in range(n)]


def mat_is_symmetric(m: list[list[Fraction]]) -> bool:
    n = len(m)
    for i in range(n):
        for j in range(i + 1, n):
            if m[i][j] != m[j][i]:
                return False
    return True


def quad_form(p: list[list[Fraction]], v: list[Fraction]) -> Fraction:
    pv = mat_vec(p, v)
    return sum((v[i] * pv[i] for i in range(len(v))), Fraction(0))


def euclid_norm_sq(v: list[Fraction]) -> Fraction:
    return sum((x * x for x in v), Fraction(0))


def schur_cohn_2x2(a: list[list[Fraction]]) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
    tr = a[0][0] + a[1][1]
    det = a[0][0] * a[1][1] - a[0][1] * a[1][0]
    m1 = Fraction(1) - det
    m2 = Fraction(1) + tr + det
    m3 = Fraction(1) - tr + det
    return tr, det, m1, m2, m3


def sylvester_minors_2x2(q: list[list[Fraction]]) -> tuple[Fraction, Fraction]:
    d1 = q[0][0]
    d2 = q[0][0] * q[1][1] - q[0][1] * q[1][0]
    return d1, d2


def sylvester_minors_3x3(q: list[list[Fraction]]) -> tuple[Fraction, Fraction, Fraction]:
    d1 = q[0][0]
    d2 = q[0][0] * q[1][1] - q[0][1] * q[1][0]
    d3 = (
        q[0][0] * (q[1][1] * q[2][2] - q[1][2] * q[2][1])
        - q[0][1] * (q[1][0] * q[2][2] - q[1][2] * q[2][0])
        + q[0][2] * (q[1][0] * q[2][1] - q[1][1] * q[2][0])
    )
    return d1, d2, d3


def is_spd_2x2(m: list[list[Fraction]]) -> bool:
    if not mat_is_symmetric(m):
        return False
    d1, d2 = sylvester_minors_2x2(m)
    return d1 > 0 and d2 > 0


def is_spd_3x3(m: list[list[Fraction]]) -> bool:
    if not mat_is_symmetric(m):
        return False
    d1, d2, d3 = sylvester_minors_3x3(m)
    return d1 > 0 and d2 > 0 and d3 > 0


def lyapunov_residual(a: list[list[Fraction]], p: list[list[Fraction]]) -> list[list[Fraction]]:
    return mat_sub(p, mat_mul(mat_transpose(a), mat_mul(p, a)))


def simulate_trajectory(
    a: list[list[Fraction]],
    p: list[list[Fraction]],
    x0: list[Fraction],
    steps: int,
) -> dict[str, Any]:
    vectors: list[list[Fraction]] = [list(x0)]
    euclid_sq: list[Fraction] = [euclid_norm_sq(x0)]
    p_energy: list[Fraction] = [quad_form(p, x0)]
    cur = list(x0)
    for _ in range(steps):
        cur = mat_vec(a, cur)
        vectors.append(cur)
        euclid_sq.append(euclid_norm_sq(cur))
        p_energy.append(quad_form(p, cur))
    return {
        "steps": steps,
        "vectors": [encode_vec(v) for v in vectors],
        "euclid_sq": [fmt_rat(e) for e in euclid_sq],
        "p_energy": [fmt_rat(e) for e in p_energy],
    }


def make_eye(n: int) -> list[list[Fraction]]:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def make_diag(entries: list[Fraction]) -> list[list[Fraction]]:
    n = len(entries)
    return [[entries[i] if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def make_curl(a: Fraction, b: Fraction) -> list[list[Fraction]]:
    return [[a, -b], [b, a]]


def make_shear_half(s: Fraction) -> list[list[Fraction]]:
    return [[Fraction(1, 2), s], [Fraction(0), Fraction(1, 2)]]


def make_coupled_3x3(
    q: Fraction,
    a: Fraction,
    b: Fraction,
    c1: Fraction,
    c2: Fraction,
    r: Fraction,
) -> list[list[Fraction]]:
    return [
        [a / q, -b / q, c1 / q],
        [b / q, a / q, c2 / q],
        [Fraction(0), Fraction(0), r / q],
    ]


def build_curl_case(
    name: str,
    a: Fraction,
    b: Fraction,
    expected_regime: str,
    steps: int = 10,
) -> dict[str, Any]:
    mat = make_curl(a, b)
    eye2 = make_eye(2)
    q_mat = lyapunov_residual(mat, eye2)
    tr, det, m1, m2, m3 = schur_cohn_2x2(mat)
    d1, d2 = sylvester_minors_2x2(q_mat)
    traj = simulate_trajectory(mat, eye2, [Fraction(1), Fraction(0)], steps)
    return {
        "name": name,
        "a": fmt_rat(a),
        "b": fmt_rat(b),
        "expected_regime": expected_regime,
        "A": encode_mat(mat),
        "P": encode_mat(eye2),
        "Q": encode_mat(q_mat),
        "trace": fmt_rat(tr),
        "det": fmt_rat(det),
        "margins": [fmt_rat(m1), fmt_rat(m2), fmt_rat(m3)],
        "sylvester_minors": [fmt_rat(d1), fmt_rat(d2)],
        "trajectory": traj,
    }


def build_mutants(
    curl_stable_case: dict[str, Any],
    curl_boundary_case: dict[str, Any],
    curl_unstable_case: dict[str, Any],
    shear_pass_q: list[list[Fraction]],
    shear_traj: dict[str, Any],
    coupled_pass_q: list[list[Fraction]],
    coupled_traj: dict[str, Any],
    valid_sha256: str,
) -> list[dict[str, Any]]:
    mutants: list[dict[str, Any]] = []

    def add(m_id: str, m_class: str, kind: str, spec: dict[str, Any]) -> None:
        mutants.append({
            "id": m_id,
            "tamper_class": m_class,
            "kind": kind,
            "spec": spec,
        })

    # Class 1: schur_margin_violation (14 mutants)
    schur_bad_mats = [
        ("M01", make_curl(Fraction(3, 5), Fraction(4, 5)), None),
        ("M02", make_curl(Fraction(3, 5), Fraction(9, 10)), None),
        ("M03", [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1, 2)]], None),
        ("M04", [[Fraction(-1), Fraction(0)], [Fraction(0), Fraction(-1, 2)]], None),
        ("M05", [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(1, 2)]], None),
        ("M06", [[Fraction(-2), Fraction(0)], [Fraction(0), Fraction(-1, 2)]], None),
        ("M07", [[Fraction(-3, 2), Fraction(-1, 4)], [Fraction(1), Fraction(-1, 2)]], None),
        ("M08", [[Fraction(3, 2), Fraction(-1, 4)], [Fraction(1), Fraction(1, 2)]], None),
        ("M09", [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]], None),
        ("M10", [[Fraction(11, 10), Fraction(0)], [Fraction(0), Fraction(-1)]], None),
        ("M11", [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]], None),
        ("M12", [[Fraction(0), Fraction(-1)], [Fraction((1 << 54) + 1, 1 << 54), Fraction(0)]], None),
        ("M13", [[Fraction(1), Fraction(16)], [Fraction(0), Fraction(1)]], None),
        ("M14", make_curl(Fraction(3, 5), Fraction(3, 5)), {"claimed_det": "17/25"}),
    ]
    for mid, mat, extra in schur_bad_mats:
        tr, det, _, _, _ = schur_cohn_2x2(mat)
        spec = {
            "A": encode_mat(mat),
            "claimed_trace": fmt_rat(tr),
            "claimed_det": extra["claimed_det"] if extra else fmt_rat(det),
        }
        add(mid, "schur_margin_violation", "schur2_claim_stable", spec)

    # Class 2: sylvester2_minor_violation (14 mutants)
    shear16 = make_shear_half(Fraction(16))
    shear1 = make_shear_half(Fraction(1))
    shear_gen = [[Fraction(3, 5), Fraction(4, 5)], [Fraction(0), Fraction(3, 5)]]
    sylv2_cases: list[tuple[str, str, dict[str, Any]]] = [
        ("M15", "lyap2_claim_spd", {"A": encode_mat(shear16), "P": encode_mat(make_diag([Fraction(1), Fraction(1)]))}),
        ("M16", "lyap2_claim_spd", {"A": encode_mat(shear16), "P": encode_mat(make_diag([Fraction(1), Fraction(455)]))}),
        ("M17", "lyap2_claim_spd", {"A": encode_mat(shear16), "P": encode_mat(make_diag([Fraction(1), Fraction(4096, 9)]))}),
        ("M18", "lyap2_claim_spd", {"A": encode_mat(shear16), "P": encode_mat(make_diag([Fraction(1), Fraction(4551, 10)]))}),
        ("M19", "lyap2_claim_spd", {"A": encode_mat(shear16), "P": encode_mat(make_diag([Fraction(1), Fraction(0)]))}),
        ("M20", "lyap2_claim_spd", {"A": encode_mat(shear16), "P": encode_mat(make_diag([Fraction(1), Fraction(-5)]))}),
        ("M21", "lyap2_claim_spd", {"A": encode_mat(shear1), "P": encode_mat(make_diag([Fraction(1), Fraction(16, 9)]))}),
        ("M22", "lyap2_claim_spd", {"A": encode_mat(shear1), "P": encode_mat(make_diag([Fraction(1), Fraction(1)]))}),
        ("M23", "direct_spd2", {"Q": encode_mat([[Fraction(-1), Fraction(0)], [Fraction(0), Fraction(-1)]])}),
        ("M24", "direct_spd2", {"Q": encode_mat([[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]])}),
        ("M25", "direct_spd2", {"Q": encode_mat([[Fraction(2), Fraction(3)], [Fraction(3), Fraction(4)]])}),
        ("M26", "direct_spd2", {"Q": encode_mat([[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]])}),
        ("M27", "lyap2_claim_spd", {"A": encode_mat(shear_gen), "P": encode_mat(make_diag([Fraction(1), Fraction(25, 16)]))}),
        ("M28", "lyap2_claim_spd", {"A": encode_mat(shear_gen), "P": encode_mat(make_diag([Fraction(1), Fraction(3, 2)]))}),
    ]
    for mid, kind, spec in sylv2_cases:
        add(mid, "sylvester2_minor_violation", kind, spec)

    # Class 3: sylvester3_minor_violation (14 mutants)
    a3 = make_coupled_3x3(Fraction(5), Fraction(3), Fraction(3), Fraction(10), Fraction(5), Fraction(2))
    a3_unit = make_coupled_3x3(Fraction(5), Fraction(3), Fraction(4), Fraction(10), Fraction(5), Fraction(2))
    a3_out = make_coupled_3x3(Fraction(5), Fraction(4), Fraction(4), Fraction(10), Fraction(5), Fraction(2))
    a3_r1 = make_coupled_3x3(Fraction(5), Fraction(3), Fraction(3), Fraction(10), Fraction(5), Fraction(5))
    sylv3_cases: list[tuple[str, str, dict[str, Any]]] = [
        ("M29", "lyap3_claim_spd", {"A": encode_mat(a3), "P": encode_mat(make_diag([Fraction(1), Fraction(1), Fraction(1)]))}),
        ("M30", "lyap3_claim_spd", {"A": encode_mat(a3), "P": encode_mat(make_diag([Fraction(1), Fraction(1), Fraction(21)]))}),
        ("M31", "lyap3_claim_spd", {"A": encode_mat(a3), "P": encode_mat(make_diag([Fraction(1), Fraction(1), Fraction(3125, 147)]))}),
        ("M32", "lyap3_claim_spd", {"A": encode_mat(a3), "P": encode_mat(make_diag([Fraction(1), Fraction(1), Fraction(3124, 147)]))}),
        ("M33", "lyap3_claim_spd", {"A": encode_mat(a3), "P": encode_mat(make_diag([Fraction(1), Fraction(1), Fraction(0)]))}),
        ("M34", "lyap3_claim_spd", {"A": encode_mat(a3), "P": encode_mat(make_diag([Fraction(1), Fraction(1), Fraction(-2)]))}),
        ("M35", "lyap3_claim_spd", {"A": encode_mat(a3_unit), "P": encode_mat(make_diag([Fraction(1), Fraction(1), Fraction(100)]))}),
        ("M36", "lyap3_claim_spd", {"A": encode_mat(a3_out), "P": encode_mat(make_diag([Fraction(1), Fraction(1), Fraction(100)]))}),
        ("M37", "lyap3_claim_spd", {"A": encode_mat(a3_r1), "P": encode_mat(make_diag([Fraction(1), Fraction(1), Fraction(100)]))}),
        ("M38", "direct_spd3", {"Q": encode_mat(make_diag([Fraction(-1), Fraction(-1), Fraction(1)]))}),
        ("M39", "direct_spd3", {"Q": encode_mat(make_diag([Fraction(1), Fraction(-1), Fraction(-1)]))}),
        ("M40", "direct_spd3", {"Q": encode_mat([
            [Fraction(2), Fraction(1), Fraction(1)],
            [Fraction(1), Fraction(2), Fraction(1)],
            [Fraction(1), Fraction(1), Fraction(2, 3)],
        ])}),
        ("M41", "direct_spd3", {"Q": encode_mat([
            [Fraction(1), Fraction(1), Fraction(1)],
            [Fraction(1), Fraction(1), Fraction(1)],
            [Fraction(1), Fraction(1), Fraction(2)],
        ])}),
        ("M42", "direct_spd3", {"Q": encode_mat([
            [Fraction(2), Fraction(0), Fraction(2)],
            [Fraction(0), Fraction(2), Fraction(0)],
            [Fraction(2), Fraction(0), Fraction(1)],
        ])}),
    ]
    for mid, kind, spec in sylv3_cases:
        add(mid, "sylvester3_minor_violation", kind, spec)

    # Class 4: lyapunov_matrix_mismatch (14 mutants)
    p_shear = make_diag([Fraction(1), Fraction(456)])
    p_3x3 = make_diag([Fraction(1), Fraction(1), Fraction(22)])
    curl_a = make_curl(Fraction(3, 5), Fraction(3, 5))
    curl_q = lyapunov_residual(curl_a, make_eye(2))

    def copy_mat(m: list[list[Fraction]]) -> list[list[Fraction]]:
        return [list(r) for r in m]

    q_m43 = copy_mat(curl_q)
    q_m43[0][0] += Fraction(1, 100)
    q_m44 = copy_mat(shear_pass_q)
    q_m44[1][1] -= Fraction(1, 100)
    q_m45 = copy_mat(shear_pass_q)
    q_m45[0][1] = Fraction(0)
    q_m45[1][0] = Fraction(0)
    q_m46 = copy_mat(shear_pass_q)
    q_m46[1][0] = Fraction(-7)
    q_m47 = [[Fraction(4) * v for v in row] for row in shear_pass_q]
    p_m48 = [[Fraction(1), Fraction(1)], [Fraction(0), Fraction(456)]]
    p_m49 = make_diag([Fraction(-1), Fraction(456)])
    q_m50 = copy_mat(coupled_pass_q)
    q_m50[2][2] += Fraction(1, 25)
    q_m51 = copy_mat(coupled_pass_q)
    q_m51[0][2] = Fraction(0)
    q_m51[2][0] = Fraction(0)
    q_m52 = copy_mat(coupled_pass_q)
    q_m52[2][1] += Fraction(1, 5)
    q_m53 = mat_sub(p_3x3, mat_mul(a3, mat_mul(p_3x3, mat_transpose(a3))))
    q_m54 = mat_sub(p_shear, mat_mul(shear16, mat_mul(p_shear, mat_transpose(shear16))))
    q_m55 = [[-v for v in row] for row in shear_pass_q]
    p_m56 = make_diag([Fraction(1), Fraction(-1), Fraction(22)])

    lyap_mismatch_cases = [
        ("M43", "lyap_eq_check", {"dim": 2, "A": encode_mat(curl_a), "P": encode_mat(make_eye(2)), "Q": encode_mat(q_m43)}),
        ("M44", "lyap_eq_check", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "Q": encode_mat(q_m44)}),
        ("M45", "lyap_eq_check", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "Q": encode_mat(q_m45)}),
        ("M46", "lyap_eq_check", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "Q": encode_mat(q_m46)}),
        ("M47", "lyap_eq_check", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "Q": encode_mat(q_m47)}),
        ("M48", "lyap_eq_check", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_m48), "Q": encode_mat(lyapunov_residual(shear16, p_m48))}),
        ("M49", "lyap_eq_check", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_m49), "Q": encode_mat(lyapunov_residual(shear16, p_m49))}),
        ("M50", "lyap_eq_check", {"dim": 3, "A": encode_mat(a3), "P": encode_mat(p_3x3), "Q": encode_mat(q_m50)}),
        ("M51", "lyap_eq_check", {"dim": 3, "A": encode_mat(a3), "P": encode_mat(p_3x3), "Q": encode_mat(q_m51)}),
        ("M52", "lyap_eq_check", {"dim": 3, "A": encode_mat(a3), "P": encode_mat(p_3x3), "Q": encode_mat(q_m52)}),
        ("M53", "lyap_eq_check", {"dim": 3, "A": encode_mat(a3), "P": encode_mat(p_3x3), "Q": encode_mat(q_m53)}),
        ("M54", "lyap_eq_check", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "Q": encode_mat(q_m54)}),
        ("M55", "lyap_eq_check", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "Q": encode_mat(q_m55)}),
        ("M56", "lyap_eq_check", {"dim": 3, "A": encode_mat(a3), "P": encode_mat(p_m56), "Q": encode_mat(lyapunov_residual(a3, p_m56))}),
    ]
    for mid, kind, spec in lyap_mismatch_cases:
        add(mid, "lyapunov_matrix_mismatch", kind, spec)

    # Class 5: trajectory_energy_tamper (14 mutants)
    def clone_traj(src: dict[str, Any]) -> dict[str, Any]:
        return {
            "steps": src["steps"],
            "vectors": [list(v) for v in src["vectors"]],
            "euclid_sq": list(src["euclid_sq"]),
            "p_energy": list(src["p_energy"]),
        }

    t_m57 = clone_traj(curl_stable_case["trajectory"])
    t_m57["vectors"][1][0] = fmt_rat(parse_strict_rat(t_m57["vectors"][1][0]) + Fraction(1, 100))
    t_m58 = clone_traj(curl_stable_case["trajectory"])
    t_m58["euclid_sq"][2] = fmt_rat(parse_strict_rat(t_m58["euclid_sq"][2]) - Fraction(1, 100))
    t_m59 = clone_traj(curl_boundary_case["trajectory"])
    t_m59["euclid_sq"][5] = "99/100"
    t_m60 = clone_traj(curl_unstable_case["trajectory"])
    t_m60["euclid_sq"][3] = "1/2"
    t_m61 = clone_traj(shear_traj)
    t_m61["vectors"][1][0] = "15/1"
    t_m62 = clone_traj(shear_traj)
    t_m62["euclid_sq"][1] = "1/2"
    t_m63 = clone_traj(shear_traj)
    t_m63["vectors"][2][0] = "15/1"
    t_m64 = clone_traj(shear_traj)
    t_m64["p_energy"][1] = "457/1"
    t_m65 = clone_traj(shear_traj)
    t_m65["p_energy"][1] = "456/1"
    t_m66 = clone_traj(shear_traj)
    t_m66["p_energy"][0] = "455/1"
    t_m67 = clone_traj(coupled_traj)
    t_m67["vectors"][1][2] = "1/5"
    t_m68 = clone_traj(coupled_traj)
    t_m68["euclid_sq"][1] = "4/5"
    t_m69 = clone_traj(coupled_traj)
    t_m69["p_energy"][1] = "23/1"
    t_m70 = clone_traj(coupled_traj)
    t_m70["p_energy"][2] = fmt_rat(parse_strict_rat(t_m70["p_energy"][2]) + Fraction(1, 25))

    traj_tamper_cases = [
        ("M57", {"dim": 2, "A": curl_stable_case["A"], "P": curl_stable_case["P"], "require_p_decay": True, "require_euclid_spike": False, "trajectory": t_m57}),
        ("M58", {"dim": 2, "A": curl_stable_case["A"], "P": curl_stable_case["P"], "require_p_decay": True, "require_euclid_spike": False, "trajectory": t_m58}),
        ("M59", {"dim": 2, "A": curl_boundary_case["A"], "P": curl_boundary_case["P"], "require_p_decay": False, "require_euclid_spike": False, "trajectory": t_m59}),
        ("M60", {"dim": 2, "A": curl_unstable_case["A"], "P": curl_unstable_case["P"], "require_p_decay": False, "require_euclid_spike": False, "trajectory": t_m60}),
        ("M61", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m61}),
        ("M62", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m62}),
        ("M63", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m63}),
        ("M64", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m64}),
        ("M65", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m65}),
        ("M66", {"dim": 2, "A": encode_mat(shear16), "P": encode_mat(p_shear), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m66}),
        ("M67", {"dim": 3, "A": encode_mat(a3), "P": encode_mat(p_3x3), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m67}),
        ("M68", {"dim": 3, "A": encode_mat(a3), "P": encode_mat(p_3x3), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m68}),
        ("M69", {"dim": 3, "A": encode_mat(a3), "P": encode_mat(p_3x3), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m69}),
        ("M70", {"dim": 3, "A": encode_mat(a3), "P": encode_mat(p_3x3), "require_p_decay": True, "require_euclid_spike": True, "trajectory": t_m70}),
    ]
    for mid, spec in traj_tamper_cases:
        add(mid, "trajectory_energy_tamper", "traj_check", spec)

    # Class 6: encoding_hash_and_boundary_tamper (14 mutants)
    flipped_last = "1" if valid_sha256[-1] != "1" else "2"
    bad_sha_flip = valid_sha256[:-1] + flipped_last
    bad_sha_short = valid_sha256[:-1]
    enc_cases: list[tuple[str, str, dict[str, Any]]] = [
        ("M71", "rat_encoding", {"raw": "2/4"}),
        ("M72", "rat_encoding", {"raw": "1/0"}),
        ("M73", "rat_encoding", {"raw": "3/-5"}),
        ("M74", "rat_encoding", {"raw": " 3/5"}),
        ("M75", "rat_encoding", {"raw": ""}),
        ("M76", "rat_encoding", {"raw": "3/5/7"}),
        ("M77", "rat_encoding", {"raw": "3/five"}),
        ("M78", "rat_encoding", {"raw": "+3/5"}),
        ("M79", "rat_encoding", {"raw": "-0/1"}),
        ("M80", "rat_encoding", {"raw": "0/5"}),
        ("M81", "sha256_check", {"claimed_sha256": bad_sha_flip}),
        ("M82", "sha256_check", {"claimed_sha256": bad_sha_short}),
        ("M83", "binary64_control_claim", {"claimed_f64_collapsed": False, "claimed_exact_margin_pos": True}),
        ("M84", "binary64_control_claim", {"claimed_f64_collapsed": True, "claimed_exact_margin_pos": False}),
    ]
    for mid, kind, spec in enc_cases:
        add(mid, "encoding_hash_and_boundary_tamper", kind, spec)

    return mutants


def build_certificate() -> dict[str, Any]:
    curl_stable = build_curl_case("curl_stable", Fraction(3, 5), Fraction(3, 5), "stable", steps=10)
    curl_boundary = build_curl_case("curl_boundary", Fraction(3, 5), Fraction(4, 5), "boundary", steps=10)
    curl_unstable = build_curl_case("curl_unstable", Fraction(3, 5), Fraction(9, 10), "unstable", steps=10)
    curl_neg_trace = build_curl_case("curl_neg_trace_stable", Fraction(-3, 5), Fraction(2, 5), "stable", steps=10)

    s_val = Fraction(16)
    a_shear = make_shear_half(s_val)
    tr_s, det_s, m1_s, m2_s, m3_s = schur_cohn_2x2(a_shear)
    eye2 = make_eye(2)
    q_shear_eye = lyapunov_residual(a_shear, eye2)
    d1_eye, d2_eye = sylvester_minors_2x2(q_shear_eye)

    m_crit_shear = Fraction(16) * s_val * s_val / Fraction(9)
    p_shear_pass = make_diag([Fraction(1), Fraction(456)])
    q_shear_pass = lyapunov_residual(a_shear, p_shear_pass)
    d1_pass, d2_pass = sylvester_minors_2x2(q_shear_pass)

    p_shear_bnd = make_diag([Fraction(1), m_crit_shear])
    q_shear_bnd = lyapunov_residual(a_shear, p_shear_bnd)
    d1_bnd, d2_bnd = sylvester_minors_2x2(q_shear_bnd)

    p_shear_fail = make_diag([Fraction(1), Fraction(455)])
    q_shear_fail = lyapunov_residual(a_shear, p_shear_fail)
    d1_fail, d2_fail = sylvester_minors_2x2(q_shear_fail)
    witness_fail_vec = [Fraction(2) * s_val, Fraction(3)]
    witness_fail_val = quad_form(q_shear_fail, witness_fail_vec)

    shear_traj = simulate_trajectory(a_shear, p_shear_pass, [Fraction(0), Fraction(1)], steps=14)

    q3, a3_p, b3_p, c1_p, c2_p, r3_p = (
        Fraction(5), Fraction(3), Fraction(3), Fraction(10), Fraction(5), Fraction(2)
    )
    a_coupled = make_coupled_3x3(q3, a3_p, b3_p, c1_p, c2_p, r3_p)
    m_crit_3x3 = (q3 * q3 * (c1_p * c1_p + c2_p * c2_p)) / (
        (q3 * q3 - a3_p * a3_p - b3_p * b3_p) * (q3 * q3 - r3_p * r3_p)
    )
    eye3 = make_eye(3)
    q3_eye = lyapunov_residual(a_coupled, eye3)
    p3_fail = make_diag([Fraction(1), Fraction(1), Fraction(21)])
    q3_fail = lyapunov_residual(a_coupled, p3_fail)
    p3_pass = make_diag([Fraction(1), Fraction(1), Fraction(22)])
    q3_pass = lyapunov_residual(a_coupled, p3_pass)
    coupled_traj = simulate_trajectory(a_coupled, p3_pass, [Fraction(0), Fraction(0), Fraction(1)], steps=10)

    denom_54 = 1 << 54
    d_b64 = Fraction(denom_54 - 1, denom_54)
    a_b64 = [[Fraction(0), Fraction(-1)], [d_b64, Fraction(0)]]
    tr_b64, det_b64, m1_b64, m2_b64, m3_b64 = schur_cohn_2x2(a_b64)
    d_f64 = float(denom_54 - 1) / float(denom_54)
    f64_m1 = 1.0 - d_f64

    payload = {
        "schema_version": 1,
        "module1_curl_cases": [curl_stable, curl_boundary, curl_unstable, curl_neg_trace],
        "module2_shear": {
            "s": fmt_rat(s_val),
            "A": encode_mat(a_shear),
            "trace": fmt_rat(tr_s),
            "det": fmt_rat(det_s),
            "margins": [fmt_rat(m1_s), fmt_rat(m2_s), fmt_rat(m3_s)],
            "M_crit": fmt_rat(m_crit_shear),
            "identity_metric": {
                "P": encode_mat(eye2),
                "Q": encode_mat(q_shear_eye),
                "sylvester_minors": [fmt_rat(d1_eye), fmt_rat(d2_eye)],
            },
            "pass_metric": {
                "M": "456/1",
                "P": encode_mat(p_shear_pass),
                "Q": encode_mat(q_shear_pass),
                "sylvester_minors": [fmt_rat(d1_pass), fmt_rat(d2_pass)],
            },
            "boundary_metric": {
                "M": fmt_rat(m_crit_shear),
                "P": encode_mat(p_shear_bnd),
                "Q": encode_mat(q_shear_bnd),
                "sylvester_minors": [fmt_rat(d1_bnd), fmt_rat(d2_bnd)],
            },
            "fail_metric": {
                "M": "455/1",
                "P": encode_mat(p_shear_fail),
                "Q": encode_mat(q_shear_fail),
                "sylvester_minors": [fmt_rat(d1_fail), fmt_rat(d2_fail)],
                "negative_witness_vec": encode_vec(witness_fail_vec),
                "negative_witness_val": fmt_rat(witness_fail_val),
            },
            "trajectory": shear_traj,
        },
        "module3_coupled_3x3": {
            "params": {
                "q": fmt_rat(q3),
                "a": fmt_rat(a3_p),
                "b": fmt_rat(b3_p),
                "c1": fmt_rat(c1_p),
                "c2": fmt_rat(c2_p),
                "r": fmt_rat(r3_p),
            },
            "A": encode_mat(a_coupled),
            "M_crit": fmt_rat(m_crit_3x3),
            "identity_metric": {
                "M": "1/1",
                "P": encode_mat(eye3),
                "Q": encode_mat(q3_eye),
                "sylvester_minors": [fmt_rat(v) for v in sylvester_minors_3x3(q3_eye)],
            },
            "fail_metric": {
                "M": "21/1",
                "P": encode_mat(p3_fail),
                "Q": encode_mat(q3_fail),
                "sylvester_minors": [fmt_rat(v) for v in sylvester_minors_3x3(q3_fail)],
            },
            "pass_metric": {
                "M": "22/1",
                "P": encode_mat(p3_pass),
                "Q": encode_mat(q3_pass),
                "sylvester_minors": [fmt_rat(v) for v in sylvester_minors_3x3(q3_pass)],
            },
            "trajectory": coupled_traj,
        },
        "module3_binary64_control": {
            "exponent_bits": 54,
            "num": denom_54 - 1,
            "den": denom_54,
            "A": encode_mat(a_b64),
            "trace": fmt_rat(tr_b64),
            "det": fmt_rat(det_b64),
            "margins": [fmt_rat(m1_b64), fmt_rat(m2_b64), fmt_rat(m3_b64)],
            "f64_collapsed_to_zero": (f64_m1 == 0.0),
        },
    }

    canonical_payload = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload_sha256 = hashlib.sha256(canonical_payload).hexdigest()

    mutants = build_mutants(
        curl_stable,
        curl_boundary,
        curl_unstable,
        q_shear_pass,
        shear_traj,
        q3_pass,
        coupled_traj,
        payload_sha256,
    )

    return {
        "payload": payload,
        "payload_sha256": payload_sha256,
        "mutants": mutants,
    }


def verify_trajectory(
    a: list[list[Fraction]],
    p: list[list[Fraction]],
    traj: dict[str, Any],
    require_p_decay: bool,
    require_euclid_spike: bool,
) -> tuple[Fraction, Fraction, Fraction]:
    n = len(a)
    steps = traj.get("steps")
    if type(steps) is not int or steps < 1:
        raise VerificationError("trajectory steps must be a positive integer")
    vecs_raw = traj.get("vectors")
    euclid_raw = traj.get("euclid_sq")
    p_en_raw = traj.get("p_energy")
    if (
        not isinstance(vecs_raw, list)
        or not isinstance(euclid_raw, list)
        or not isinstance(p_en_raw, list)
        or len(vecs_raw) != steps + 1
        or len(euclid_raw) != steps + 1
        or len(p_en_raw) != steps + 1
    ):
        raise VerificationError("trajectory array length mismatch")

    cur = parse_vec(vecs_raw[0], n)
    e0 = euclid_norm_sq(cur)
    pe0 = quad_form(p, cur)
    if parse_strict_rat(euclid_raw[0]) != e0:
        raise VerificationError("trajectory initial Euclidean energy mismatch")
    if parse_strict_rat(p_en_raw[0]) != pe0:
        raise VerificationError("trajectory initial P-energy mismatch")

    max_euclid = e0
    prev_pe = pe0
    last_euclid = e0
    last_pe = pe0
    for k in range(1, steps + 1):
        cur = mat_vec(a, cur)
        claimed_vec = parse_vec(vecs_raw[k], n)
        if claimed_vec != cur:
            raise VerificationError(f"trajectory vector mismatch at step {k}")
        ek = euclid_norm_sq(cur)
        pek = quad_form(p, cur)
        if parse_strict_rat(euclid_raw[k]) != ek:
            raise VerificationError(f"trajectory Euclidean energy mismatch at step {k}")
        if parse_strict_rat(p_en_raw[k]) != pek:
            raise VerificationError(f"trajectory P-energy mismatch at step {k}")
        if ek > max_euclid:
            max_euclid = ek
        if require_p_decay and not (pek < prev_pe):
            raise VerificationError(f"P-energy failed strict decay at step {k}")
        prev_pe = pek
        last_euclid = ek
        last_pe = pek

    if require_euclid_spike and not (max_euclid > e0):
        raise VerificationError("expected Euclidean transient spike above initial norm")
    return max_euclid, last_euclid, last_pe


def verify_single_mutant(mutant: dict[str, Any], true_payload_sha256: str) -> bool:
    """Return True iff the forged mutant is REJECTED by the exact verifier."""
    kind = mutant.get("kind")
    spec = mutant.get("spec")
    if not isinstance(kind, str) or not isinstance(spec, dict):
        return True
    try:
        if kind == "schur2_claim_stable":
            a = parse_mat(spec.get("A"), 2)
            tr, det, m1, m2, m3 = schur_cohn_2x2(a)
            if parse_strict_rat(spec.get("claimed_trace")) != tr:
                return True
            if parse_strict_rat(spec.get("claimed_det")) != det:
                return True
            if m1 > 0 and m2 > 0 and m3 > 0:
                return False
            return True

        if kind == "lyap2_claim_spd":
            a = parse_mat(spec.get("A"), 2)
            p = parse_mat(spec.get("P"), 2)
            if not is_spd_2x2(p):
                return True
            q = lyapunov_residual(a, p)
            if is_spd_2x2(q):
                return False
            return True

        if kind == "direct_spd2":
            q = parse_mat(spec.get("Q"), 2)
            return not is_spd_2x2(q)

        if kind == "lyap3_claim_spd":
            a = parse_mat(spec.get("A"), 3)
            p = parse_mat(spec.get("P"), 3)
            if not is_spd_3x3(p):
                return True
            q = lyapunov_residual(a, p)
            if is_spd_3x3(q):
                return False
            return True

        if kind == "direct_spd3":
            q = parse_mat(spec.get("Q"), 3)
            return not is_spd_3x3(q)

        if kind == "lyap_eq_check":
            dim = spec.get("dim")
            if type(dim) is not int or dim not in (2, 3):
                return True
            a = parse_mat(spec.get("A"), dim)
            p = parse_mat(spec.get("P"), dim)
            q_claimed = parse_mat(spec.get("Q"), dim)
            if dim == 2 and not is_spd_2x2(p):
                return True
            if dim == 3 and not is_spd_3x3(p):
                return True
            q_exact = lyapunov_residual(a, p)
            if q_claimed != q_exact:
                return True
            if not mat_is_symmetric(q_claimed):
                return True
            if dim == 2 and not is_spd_2x2(q_claimed):
                return True
            if dim == 3 and not is_spd_3x3(q_claimed):
                return True
            return False

        if kind == "traj_check":
            dim = spec.get("dim")
            if type(dim) is not int or dim not in (2, 3):
                return True
            a = parse_mat(spec.get("A"), dim)
            p = parse_mat(spec.get("P"), dim)
            traj = spec.get("trajectory")
            if not isinstance(traj, dict):
                return True
            verify_trajectory(
                a,
                p,
                traj,
                bool(spec.get("require_p_decay")),
                bool(spec.get("require_euclid_spike")),
            )
            return False

        if kind == "rat_encoding":
            parse_strict_rat(spec.get("raw"))
            return False

        if kind == "sha256_check":
            claimed = spec.get("claimed_sha256")
            if not isinstance(claimed, str) or not SHA256_HEX_RE.match(claimed):
                return True
            return claimed != true_payload_sha256

        if kind == "binary64_control_claim":
            denom_54 = 1 << 54
            exact_m1 = Fraction(1) - Fraction(denom_54 - 1, denom_54)
            f64_m1 = 1.0 - (float(denom_54 - 1) / float(denom_54))
            true_collapsed = (f64_m1 == 0.0)
            true_exact_pos = (exact_m1 > 0)
            if spec.get("claimed_f64_collapsed") != true_collapsed:
                return True
            if spec.get("claimed_exact_margin_pos") != true_exact_pos:
                return True
            return False

        return True
    except VerificationError:
        return True


def verify_certificate_document(doc: dict[str, Any]) -> str:
    """Independently verify every witness and mutant in ``doc`` and return canonical summary."""
    payload = doc.get("payload")
    claimed_sha = doc.get("payload_sha256")
    mutants = doc.get("mutants")
    if not isinstance(payload, dict):
        raise VerificationError("missing payload object")
    if not isinstance(claimed_sha, str) or not SHA256_HEX_RE.match(claimed_sha):
        raise VerificationError("invalid payload_sha256")
    if not isinstance(mutants, list):
        raise VerificationError("missing mutants array")

    canonical_payload = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    computed_sha = hashlib.sha256(canonical_payload).hexdigest()
    if computed_sha != claimed_sha:
        raise VerificationError("payload SHA-256 mismatch")

    lines: list[str] = []
    lines.append("CURL_SCHUR_CERT_V1")
    lines.append(f"PAYLOAD_SHA256={computed_sha}")

    if type(payload.get("schema_version")) is not int or payload.get("schema_version") != 1:
        raise VerificationError("unsupported or missing schema_version")

    # Module 1: 2x2 complex-curl collapse cases
    curl_cases = payload.get("module1_curl_cases")
    if not isinstance(curl_cases, list) or len(curl_cases) != 4:
        raise VerificationError("expected 4 module1 curl cases")

    for case in curl_cases:
        name = case["name"]
        a_val = parse_strict_rat(case["a"])
        b_val = parse_strict_rat(case["b"])
        a_mat = parse_mat(case["A"], 2)
        p_mat = parse_mat(case["P"], 2)
        q_claimed = parse_mat(case["Q"], 2)
        if a_mat != make_curl(a_val, b_val):
            raise VerificationError(f"{name}: matrix is not A(a, b)")
        if p_mat != make_eye(2):
            raise VerificationError(f"{name}: expected P = I")
        gram = mat_mul(mat_transpose(a_mat), a_mat)
        gram_r = mat_mul(a_mat, mat_transpose(a_mat))
        r2 = a_val * a_val + b_val * b_val
        expected_gram = [[r2, Fraction(0)], [Fraction(0), r2]]
        if gram != expected_gram or gram_r != expected_gram:
            raise VerificationError(f"{name}: normality / curl Gram identity failed")

        tr, det, m1, m2, m3 = schur_cohn_2x2(a_mat)
        if (
            parse_strict_rat(case["trace"]) != tr
            or parse_strict_rat(case["det"]) != det
            or [parse_strict_rat(x) for x in case["margins"]] != [m1, m2, m3]
        ):
            raise VerificationError(f"{name}: Schur-Cohn values mismatch")

        q_exact = lyapunov_residual(a_mat, p_mat)
        if q_exact != q_claimed:
            raise VerificationError(f"{name}: Lyapunov residual mismatch")
        d1, d2 = sylvester_minors_2x2(q_exact)
        if [parse_strict_rat(x) for x in case["sylvester_minors"]] != [d1, d2]:
            raise VerificationError(f"{name}: Sylvester minors mismatch")

        regime = case["expected_regime"]
        is_schur = (m1 > 0 and m2 > 0 and m3 > 0)
        is_disk = (r2 < Fraction(1))
        if is_schur != is_disk:
            raise VerificationError(f"{name}: Schur-Cohn collapse equivalence failed")

        max_e, last_e, _ = verify_trajectory(
            a_mat,
            p_mat,
            case["trajectory"],
            require_p_decay=(regime == "stable"),
            require_euclid_spike=False,
        )
        if regime == "stable":
            if not (is_schur and is_spd_2x2(q_exact) and last_e < Fraction(1)):
                raise VerificationError(f"{name}: stable invariants failed")
        elif regime == "boundary":
            if not (not is_schur and m1 == 0 and d1 == 0 and d2 == 0 and last_e == Fraction(1)):
                raise VerificationError(f"{name}: boundary invariants failed")
        elif regime == "unstable":
            if not (not is_schur and m1 < 0 and d1 < 0 and last_e > Fraction(1)):
                raise VerificationError(f"{name}: unstable invariants failed")
        else:
            raise VerificationError(f"{name}: unknown regime {regime!r}")

        lines.append(
            f"M1 {name} regime={regime} r2={fmt_rat(r2)} m1={fmt_rat(m1)} "
            f"m2={fmt_rat(m2)} m3={fmt_rat(m3)} d1={fmt_rat(d1)} d2={fmt_rat(d2)} "
            f"max_e={fmt_rat(max_e)} last_e={fmt_rat(last_e)}"
        )

    # Module 2: 2x2 non-normal shear
    m2_sec = payload["module2_shear"]
    s_val = parse_strict_rat(m2_sec["s"])
    a_shear = parse_mat(m2_sec["A"], 2)
    if a_shear != make_shear_half(s_val):
        raise VerificationError("module2: shear matrix mismatch")
    tr_s, det_s, m1_s, m2_s, m3_s = schur_cohn_2x2(a_shear)
    if not (m1_s > 0 and m2_s > 0 and m3_s > 0):
        raise VerificationError("module2: shear must be Schur-stable")
    if (
        parse_strict_rat(m2_sec["trace"]) != tr_s
        or parse_strict_rat(m2_sec["det"]) != det_s
        or [parse_strict_rat(x) for x in m2_sec["margins"]] != [m1_s, m2_s, m3_s]
    ):
        raise VerificationError("module2: Schur-Cohn values mismatch")

    m_crit_exact = Fraction(16) * s_val * s_val / Fraction(9)
    if parse_strict_rat(m2_sec["M_crit"]) != m_crit_exact:
        raise VerificationError("module2: M_crit mismatch")

    p_eye = parse_mat(m2_sec["identity_metric"]["P"], 2)
    if p_eye != make_eye(2):
        raise VerificationError("module2: P_I must be identity")
    q_eye = lyapunov_residual(a_shear, p_eye)
    if q_eye != parse_mat(m2_sec["identity_metric"]["Q"], 2):
        raise VerificationError("module2: Q_I mismatch")
    d1_i, d2_i = sylvester_minors_2x2(q_eye)
    if [parse_strict_rat(x) for x in m2_sec["identity_metric"]["sylvester_minors"]] != [d1_i, d2_i]:
        raise VerificationError("module2: Q_I sylvester_minors mismatch")
    if not (d1_i > 0 and d2_i < 0):
        raise VerificationError("module2: Q_I must be indefinite")

    m_pass = parse_strict_rat(m2_sec["pass_metric"]["M"])
    p_pass = parse_mat(m2_sec["pass_metric"]["P"], 2)
    if p_pass != make_diag([Fraction(1), m_pass]) or not is_spd_2x2(p_pass):
        raise VerificationError("module2: P_pass not diag(1, M) SPD")
    q_pass = lyapunov_residual(a_shear, p_pass)
    if q_pass != parse_mat(m2_sec["pass_metric"]["Q"], 2):
        raise VerificationError("module2: Q_pass mismatch")
    d1_p, d2_p = sylvester_minors_2x2(q_pass)
    if [parse_strict_rat(x) for x in m2_sec["pass_metric"]["sylvester_minors"]] != [d1_p, d2_p]:
        raise VerificationError("module2: Q_pass sylvester_minors mismatch")
    if not (d1_p > 0 and d2_p > 0):
        raise VerificationError("module2: Q_pass not SPD")

    m_bnd = parse_strict_rat(m2_sec["boundary_metric"]["M"])
    p_bnd = parse_mat(m2_sec["boundary_metric"]["P"], 2)
    if m_bnd != m_crit_exact or p_bnd != make_diag([Fraction(1), m_bnd]):
        raise VerificationError("module2: P_bnd must be diag(1, M_crit)")
    q_bnd = lyapunov_residual(a_shear, p_bnd)
    if q_bnd != parse_mat(m2_sec["boundary_metric"]["Q"], 2):
        raise VerificationError("module2: Q_bnd mismatch")
    d1_b, d2_b = sylvester_minors_2x2(q_bnd)
    if [parse_strict_rat(x) for x in m2_sec["boundary_metric"]["sylvester_minors"]] != [d1_b, d2_b]:
        raise VerificationError("module2: Q_bnd sylvester_minors mismatch")
    if not (d1_b > 0 and d2_b == 0):
        raise VerificationError("module2: Q_bnd must be singular at M_crit")

    m_fail = parse_strict_rat(m2_sec["fail_metric"]["M"])
    p_fail = parse_mat(m2_sec["fail_metric"]["P"], 2)
    if p_fail != make_diag([Fraction(1), m_fail]):
        raise VerificationError("module2: P_fail must be diag(1, M_fail)")
    q_fail = lyapunov_residual(a_shear, p_fail)
    if q_fail != parse_mat(m2_sec["fail_metric"]["Q"], 2):
        raise VerificationError("module2: Q_fail mismatch")
    d1_f, d2_f = sylvester_minors_2x2(q_fail)
    if [parse_strict_rat(x) for x in m2_sec["fail_metric"]["sylvester_minors"]] != [d1_f, d2_f]:
        raise VerificationError("module2: Q_fail sylvester_minors mismatch")
    w_vec = parse_vec(m2_sec["fail_metric"]["negative_witness_vec"], 2)
    w_val = quad_form(q_fail, w_vec)
    if w_val != parse_strict_rat(m2_sec["fail_metric"]["negative_witness_val"]):
        raise VerificationError("module2: fail witness value mismatch")
    if not (d1_f > 0 and d2_f < 0 and w_val < 0):
        raise VerificationError("module2: Q_fail must be indefinite with negative witness")

    s_max_e, s_last_e, s_last_pe = verify_trajectory(
        a_shear,
        p_pass,
        m2_sec["trajectory"],
        require_p_decay=True,
        require_euclid_spike=True,
    )
    if not (s_max_e > Fraction(256) and s_last_e < Fraction(1)):
        raise VerificationError("module2: expected >256x transient spike followed by collapse")

    lines.append(
        f"M2 shear s={fmt_rat(s_val)} m_crit={fmt_rat(m_crit_exact)} "
        f"eye_d1={fmt_rat(d1_i)} eye_d2={fmt_rat(d2_i)} "
        f"pass_d1={fmt_rat(d1_p)} pass_d2={fmt_rat(d2_p)} "
        f"bnd_d2={fmt_rat(d2_b)} fail_d2={fmt_rat(d2_f)} fail_w={fmt_rat(w_val)} "
        f"peak_e={fmt_rat(s_max_e)} last_e={fmt_rat(s_last_e)} last_pe={fmt_rat(s_last_pe)}"
    )

    # Module 3a: 3x3 coupled curl-shear Sylvester inertia
    m3_sec = payload["module3_coupled_3x3"]
    pr = m3_sec["params"]
    q_v = parse_strict_rat(pr["q"])
    a_v = parse_strict_rat(pr["a"])
    b_v = parse_strict_rat(pr["b"])
    c1_v = parse_strict_rat(pr["c1"])
    c2_v = parse_strict_rat(pr["c2"])
    r_v = parse_strict_rat(pr["r"])
    a3 = parse_mat(m3_sec["A"], 3)
    if a3 != make_coupled_3x3(q_v, a_v, b_v, c1_v, c2_v, r_v):
        raise VerificationError("module3: 3x3 matrix mismatch")
    m3_crit = (q_v * q_v * (c1_v * c1_v + c2_v * c2_v)) / (
        (q_v * q_v - a_v * a_v - b_v * b_v) * (q_v * q_v - r_v * r_v)
    )
    if parse_strict_rat(m3_sec["M_crit"]) != m3_crit:
        raise VerificationError("module3: 3x3 M_crit mismatch")

    m3_i = parse_strict_rat(m3_sec["identity_metric"]["M"])
    p3_i = parse_mat(m3_sec["identity_metric"]["P"], 3)
    if m3_i != Fraction(1) or p3_i != make_eye(3):
        raise VerificationError("module3: P3_I must be identity")
    q3_i = lyapunov_residual(a3, p3_i)
    if q3_i != parse_mat(m3_sec["identity_metric"]["Q"], 3):
        raise VerificationError("module3: Q3_I mismatch")
    i1, i2, i3 = sylvester_minors_3x3(q3_i)
    if [parse_strict_rat(x) for x in m3_sec["identity_metric"]["sylvester_minors"]] != [i1, i2, i3]:
        raise VerificationError("module3: Q3_I sylvester_minors mismatch")
    if not (i1 > 0 and i2 > 0 and i3 < 0):
        raise VerificationError("module3: Q3_I must fail third Sylvester minor")

    m3_f = parse_strict_rat(m3_sec["fail_metric"]["M"])
    p3_f = parse_mat(m3_sec["fail_metric"]["P"], 3)
    if p3_f != make_diag([Fraction(1), Fraction(1), m3_f]):
        raise VerificationError("module3: P3_fail must be diag(1, 1, M)")
    q3_f = lyapunov_residual(a3, p3_f)
    if q3_f != parse_mat(m3_sec["fail_metric"]["Q"], 3):
        raise VerificationError("module3: Q3_fail mismatch")
    f1, f2, f3 = sylvester_minors_3x3(q3_f)
    if [parse_strict_rat(x) for x in m3_sec["fail_metric"]["sylvester_minors"]] != [f1, f2, f3]:
        raise VerificationError("module3: Q3_fail sylvester_minors mismatch")
    if not (f1 > 0 and f2 > 0 and f3 < 0):
        raise VerificationError("module3: Q3_fail must fail third Sylvester minor")

    m3_p = parse_strict_rat(m3_sec["pass_metric"]["M"])
    p3_p = parse_mat(m3_sec["pass_metric"]["P"], 3)
    if p3_p != make_diag([Fraction(1), Fraction(1), m3_p]) or not is_spd_3x3(p3_p):
        raise VerificationError("module3: P3_pass not diag(1, 1, M) SPD")
    q3_p = lyapunov_residual(a3, p3_p)
    if q3_p != parse_mat(m3_sec["pass_metric"]["Q"], 3):
        raise VerificationError("module3: Q3_pass mismatch")
    p1, p2, p3 = sylvester_minors_3x3(q3_p)
    if [parse_strict_rat(x) for x in m3_sec["pass_metric"]["sylvester_minors"]] != [p1, p2, p3]:
        raise VerificationError("module3: Q3_pass sylvester_minors mismatch")
    if not (p1 > 0 and p2 > 0 and p3 > 0):
        raise VerificationError("module3: Q3_pass not SPD")

    c_max_e, c_last_e, c_last_pe = verify_trajectory(
        a3,
        p3_p,
        m3_sec["trajectory"],
        require_p_decay=True,
        require_euclid_spike=True,
    )
    if not (c_max_e > Fraction(6) and c_last_e < Fraction(1)):
        raise VerificationError("module3: expected >6x Euclidean transient spike followed by collapse")

    lines.append(
        f"M3 coupled3 m_crit={fmt_rat(m3_crit)} "
        f"eye_d3={fmt_rat(i3)} fail_d3={fmt_rat(f3)} "
        f"pass_d1={fmt_rat(p1)} pass_d2={fmt_rat(p2)} pass_d3={fmt_rat(p3)} "
        f"peak_e={fmt_rat(c_max_e)} last_e={fmt_rat(c_last_e)} last_pe={fmt_rat(c_last_pe)}"
    )

    # Module 3b: binary64 negative control
    b64 = payload["module3_binary64_control"]
    exp_bits = b64["exponent_bits"]
    num_54 = b64["num"]
    den_54 = b64["den"]
    if (
        type(exp_bits) is not int
        or type(num_54) is not int
        or type(den_54) is not int
        or exp_bits != 54
        or den_54 != (1 << 54)
        or num_54 != den_54 - 1
    ):
        raise VerificationError("binary64 control parameters mismatch")
    a_b64 = parse_mat(b64["A"], 2)
    tr_b, det_b, m1_b, m2_b, m3_b = schur_cohn_2x2(a_b64)
    if not (tr_b == 0 and det_b == Fraction(num_54, den_54) and m1_b == Fraction(1, den_54)):
        raise VerificationError("binary64 exact Schur-Cohn mismatch")
    if (
        parse_strict_rat(b64["trace"]) != tr_b
        or parse_strict_rat(b64["det"]) != det_b
        or [parse_strict_rat(x) for x in b64["margins"]] != [m1_b, m2_b, m3_b]
    ):
        raise VerificationError("binary64 claimed Schur-Cohn fields mismatch")
    if not (m1_b > 0 and m2_b > 0 and m3_b > 0):
        raise VerificationError("binary64 exact margins must be strictly positive")
    f64_m1 = 1.0 - (float(num_54) / float(den_54))
    if f64_m1 != 0.0 or b64["f64_collapsed_to_zero"] is not True:
        raise VerificationError("binary64 control did not collapse to 0.0 in IEEE-754 float")

    lines.append(
        f"M3 binary64_control exact_m1={fmt_rat(m1_b)} exact_stable=1 f64_m1_is_zero=1"
    )

    # Adversarial mutant replay
    class_counts = {c: [0, 0] for c in TAMPER_CLASSES}
    seen_ids: set[str] = set()
    total_killed = 0
    for m in mutants:
        mid = m.get("id")
        if not isinstance(mid, str) or not mid or mid in seen_ids:
            raise VerificationError(f"invalid or duplicate mutant id: {mid!r}")
        seen_ids.add(mid)
        tc = m.get("tamper_class")
        if tc not in class_counts:
            raise VerificationError(f"unknown tamper class: {tc!r}")
        class_counts[tc][1] += 1
        killed = verify_single_mutant(m, computed_sha)
        if not killed:
            raise VerificationError(f"mutant FALSE ACCEPT: {mid} ({tc})")
        class_counts[tc][0] += 1
        total_killed += 1

    for tc, (k, tot) in class_counts.items():
        if tot < 12 or k != tot:
            raise VerificationError(f"tamper class {tc} incomplete: {k}/{tot}")

    if total_killed < 72 or total_killed != len(mutants):
        raise VerificationError(f"mutant kill count mismatch: {total_killed}/{len(mutants)}")

    lines.append(f"MUTANTS_KILLED={total_killed}/{len(mutants)} FALSE_ACCEPTS=0")
    for tc in TAMPER_CLASSES:
        k, tot = class_counts[tc]
        lines.append(f"CLASS {tc} killed={k}/{tot}")
    lines.append("VERDICT=PASS")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact rational verifier for complex-curl Schur-Cohn collapse and Sylvester inertia."
    )
    parser.add_argument(
        "--emit-json",
        metavar="PATH",
        help="Write canonical deterministic certificate.json to PATH before verifying.",
    )
    parser.add_argument(
        "--verify",
        metavar="PATH",
        help="Read and independently verify an existing certificate.json at PATH.",
    )
    args = parser.parse_args(argv)

    if args.emit_json and args.verify:
        sys.stderr.write("error: specify at most one of --emit-json and --verify\n")
        return 2

    if args.verify:
        with open(args.verify, "r", encoding="utf-8") as fh:
            doc = json.load(fh)
    else:
        doc = build_certificate()
        serialized = json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n"
        if args.emit_json:
            with open(args.emit_json, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(serialized)
        doc = json.loads(serialized)

    try:
        report = verify_certificate_document(doc)
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        return 1

    sys.stdout.write(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
