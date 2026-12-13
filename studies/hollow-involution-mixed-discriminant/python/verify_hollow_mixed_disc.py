#!/usr/bin/env python3
"""Exact-Q verifier for Hollow-Involution Complementarity & Non-Commuting
Mixed-Discriminant Capacity Gap (zero floats, zero bare assert statements).

Run in all three isolated Python modes:
  python3 -I -B verify_hollow_mixed_disc.py --json
  python3 -I -O -B verify_hollow_mixed_disc.py --json
  python3 -I -B -W error verify_hollow_mixed_disc.py --json
"""

from fractions import Fraction
import argparse
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path


def require(cond, msg):
    """Explicit exception gate (never stripped by python -O)."""
    if not cond:
        raise ValueError(f"Verification failed: {msg}")


# ---------------------------------------------------------------------------
# Exact quadratic and quartic integer rings (zero floating-point arithmetic)
# ---------------------------------------------------------------------------

def qext_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qext_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qext_neg(x):
    return (-x[0], -x[1])


def qext_mul(x, y, rad):
    return (x[0] * y[0] + rad * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qext_scale(s, x):
    return (s * x[0], s * x[1])


def zalpha_add(x, y):
    return tuple(x[i] + y[i] for i in range(4))


def zalpha_sub(x, y):
    return tuple(x[i] - y[i] for i in range(4))


def zalpha_neg(x):
    return tuple(-c for c in x)


def zalpha_scale(s, x):
    return tuple(s * c for c in x)


def zalpha_mul(x, y):
    """Exact multiplication in Z[alpha] / (alpha^4 - 5*alpha^2 + 5),
    where alpha = 2 * sin(pi / 5)."""
    p = [0] * 7
    for i in range(4):
        for j in range(4):
            p[i + j] += x[i] * y[j]
    # Reduce alpha^6, alpha^5, alpha^4 using alpha^4 = 5*alpha^2 - 5
    for k in (6, 5, 4):
        c = p[k]
        p[k] = 0
        p[k - 2] += 5 * c
        p[k - 4] -= 5 * c
    return (p[0], p[1], p[2], p[3])


# ---------------------------------------------------------------------------
# Exact integer / ring matrix helpers
# ---------------------------------------------------------------------------

def mat_transpose(A):
    rows = len(A)
    cols = len(A[0])
    return [[A[i][j] for i in range(rows)] for j in range(cols)]


def mat_mul_int(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def mat_add_int(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_int(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul_qext(A, B, rad):
    m, k, n = len(A), len(B), len(B[0])
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            acc = (0, 0)
            for t in range(k):
                acc = qext_add(acc, qext_mul(A[i][t], B[t][j], rad))
            row.append(acc)
        out.append(row)
    return out


def mat_add_qext(A, B):
    return [[qext_add(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_qext(A, B):
    return [[qext_sub(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def submatrix(M, idx):
    return [[M[i][j] for j in idx] for i in idx]


def det2_int(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def det2_qext(M, rad):
    return qext_sub(qext_mul(M[0][0], M[1][1], rad), qext_mul(M[0][1], M[1][0], rad))


def det3_int(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def det4_int(M):
    total = 0
    for c in range(4):
        minor = [[M[r][j] for j in range(4) if j != c] for r in range(1, 4)]
        term = M[0][c] * det3_int(minor)
        total += term if (c % 2 == 0) else -term
    return total


def mixed_disc2_int(A, B):
    return A[0][0] * B[1][1] + A[1][1] * B[0][0] - A[0][1] * B[1][0] - A[1][0] * B[0][1]


def mixed_disc2_qext(A, B, rad):
    t1 = qext_mul(A[0][0], B[1][1], rad)
    t2 = qext_mul(A[1][1], B[0][0], rad)
    t3 = qext_mul(A[0][1], B[1][0], rad)
    t4 = qext_mul(A[1][0], B[0][1], rad)
    return qext_sub(qext_sub(qext_add(t1, t2), t3), t4)


def mixed_disc3_int(A, B, C):
    return (
        det3_int(mat_add_int(mat_add_int(A, B), C))
        - det3_int(mat_add_int(A, B))
        - det3_int(mat_add_int(A, C))
        - det3_int(mat_add_int(B, C))
        + det3_int(A)
        + det3_int(B)
        + det3_int(C)
    )


def trace_int(M):
    return sum(M[i][i] for i in range(len(M)))


def frob_sq_int(M):
    return sum(M[i][j] * M[i][j] for i in range(len(M)) for j in range(len(M[0])))


def e2_3_int(M):
    return (
        (M[0][0] * M[1][1] - M[0][1] * M[1][0])
        + (M[0][0] * M[2][2] - M[0][2] * M[2][0])
        + (M[1][1] * M[2][2] - M[1][2] * M[2][1])
    )


def diag_pinch_int(M):
    n = len(M)
    return [[M[i][j] if i == j else 0 for j in range(n)] for i in range(n)]


def frac_str(q):
    return f"{q.numerator}/{q.denominator}"


# ---------------------------------------------------------------------------
# Family A: Hollow-Involution Complementarity & GTZ Submatrix Conditioning
# ---------------------------------------------------------------------------

def verify_family_a(fault=None):
    # Witness A1: 6x3 Icosahedral ETF in Z[sqrt(5)]
    # Rows of V_ico (scaled so V^T V = 4*(5 + sqrt(5))*I_3, row norms = 2*(5 + sqrt(5)))
    zero = (0, 0)
    two = (2, 0)
    p = (1, 1)    # 1 + sqrt(5)
    mp = (-1, -1) # -(1 + sqrt(5))
    V_ico = [
        [zero, two, p],
        [zero, two, mp],
        [two, p, zero],
        [two, mp, zero],
        [p, zero, two],
        [mp, zero, two],
    ]
    VtV = mat_mul_qext(mat_transpose(V_ico), V_ico, 5)
    col_norm = (20, 4)  # 4*(5 + sqrt(5))
    for i in range(3):
        for j in range(3):
            expected = col_norm if i == j else zero
            require(VtV[i][j] == expected, f"V_ico^T V_ico mismatch at ({i},{j})")

    VVt = mat_mul_qext(V_ico, mat_transpose(V_ico), 5)
    row_norm = (10, 2)  # 2*(5 + sqrt(5))
    for i in range(6):
        require(VVt[i][i] == row_norm, f"V_ico row norm mismatch at {i}")

    # Extract exact integer conference matrix C_ico satisfying:
    # 2 * V_ico * V_ico^T - col_norm * I_6 = 4*(1 + sqrt(5)) * C_ico
    scale_c = (4, 4)
    C_ico = []
    for i in range(6):
        row = []
        for j in range(6):
            val = qext_scale(2, VVt[i][j])
            if i == j:
                val = qext_sub(val, col_norm)
            if val == zero:
                c_ij = 0
            elif val == scale_c:
                c_ij = 1
            elif val == qext_neg(scale_c):
                c_ij = -1
            else:
                raise ValueError(f"Unexpected C_ico entry at ({i},{j}): {val}")
            row.append(c_ij)
        C_ico.append(row)

    if fault == "M01_c_ico_asymmetric_sign":
        C_ico[0][1] = -C_ico[0][1]
    elif fault == "M02_c_ico_sym_involution_break":
        C_ico[0][1] = -C_ico[0][1]
        C_ico[1][0] = -C_ico[1][0]

    require(C_ico == mat_transpose(C_ico), "C_ico not symmetric")
    require(all(C_ico[i][i] == 0 for i in range(6)), "C_ico not hollow")
    C_sq = mat_mul_int(C_ico, C_ico)
    for i in range(6):
        for j in range(6):
            require(C_sq[i][j] == (5 if i == j else 0), f"C_ico^2 != 5 I at ({i},{j})")
    conf_sq_scalar = C_sq[0][0]

    # Exhaustive check of all C(6,3)=20 triples and 10 complementary pairs
    pos_triples = 0
    neg_triples = 0
    comp_pairs_ok = 0
    all_idx = set(range(6))
    for S in itertools.combinations(range(6), 3):
        Sc = tuple(sorted(all_idx - set(S)))
        A = submatrix(C_ico, S)
        D = submatrix(C_ico, Sc)
        B = [[C_ico[i][j] for j in Sc] for i in S]
        Bt = mat_transpose(B)
        # Coupled block involution equations: A^2 + B B^T = 5 I, A B + B D = 0
        A2_BBt = mat_add_int(mat_mul_int(A, A), mat_mul_int(B, Bt))
        AB_BD = mat_add_int(mat_mul_int(A, B), mat_mul_int(B, D))
        for i in range(3):
            for j in range(3):
                require(A2_BBt[i][j] == (5 if i == j else 0), "Block A^2+BB^T != 5I")
                require(AB_BD[i][j] == 0, "Block AB+BD != 0")
        wS = A[0][1] ** 2 + A[0][2] ** 2 + A[1][2] ** 2
        wSc = D[0][1] ** 2 + D[0][2] ** 2 + D[1][2] ** 2
        detS = det3_int(A)
        detSc = det3_int(D)
        require(wS == 3 and wSc == 3, "Icosahedral triple W != 3")
        require(detS == -detSc, "Complementary triple det not negated")
        require(detS in (2, -2), "Unexpected icosahedral triple det")
        # Verify exact charpoly factorization at integer points t in {-2,-1,0,1,2,3}
        for t in range(-2, 4):
            M_t = [[(t if i == j else 0) - A[i][j] for j in range(3)] for i in range(3)]
            cp = det3_int(M_t)
            if detS == 2:
                expected_cp = (t - 2) * (t + 1) * (t + 1)
            else:
                expected_cp = (t + 2) * (t - 1) * (t - 1)
            require(cp == expected_cp, f"Icosahedral charpoly mismatch for {S} at t={t}")
        if detS == 2:
            pos_triples += 1
        else:
            neg_triples += 1
        if S < Sc:
            comp_pairs_ok += 1

    require(pos_triples == 10 and neg_triples == 10 and comp_pairs_ok == 10, "Triple counts wrong")

    # Witness A2: Sharp 6x3 pentagram constant in Z[alpha]/(alpha^4 - 5*alpha^2 + 5)
    one_a = (1, 0, 0, 0)
    alpha = (0, 1, 0, 0)
    alpha2 = zalpha_mul(alpha, alpha)
    alpha3 = zalpha_mul(alpha2, alpha)
    alpha4 = zalpha_mul(alpha2, alpha2)
    minpoly_const = 4 if fault == "M05_zalpha_minpoly_const" else 5
    minpoly_res = zalpha_add(zalpha_sub(alpha4, zalpha_scale(5, alpha2)), zalpha_scale(minpoly_const, one_a))
    require(minpoly_res == (0, 0, 0, 0), "ZAlpha minpoly failed")

    sqrt5_a = zalpha_sub(zalpha_scale(5, one_a), zalpha_scale(2, alpha2))
    sqrt5_sq_a = zalpha_mul(sqrt5_a, sqrt5_a)
    require(sqrt5_sq_a == (5, 0, 0, 0), "(5 - 2 alpha^2)^2 != 5")

    two_c = zalpha_sub(zalpha_scale(2, one_a), alpha2)
    two_rstar = zalpha_sub(zalpha_scale(3, alpha), alpha3)
    pyth_pent = zalpha_add(zalpha_mul(two_c, two_c), zalpha_mul(two_rstar, two_rstar))
    require(pyth_pent == (4, 0, 0, 0), "(2c)^2 + (2r_*)^2 != 4")

    # Exact sharp attainment characteristic polynomial check at mu = -alpha:
    # (-alpha)^3 - 3*(-alpha) - (3*alpha - alpha^3) = 0
    neg_alpha = zalpha_neg(alpha)
    eval_att = zalpha_sub(
        zalpha_sub(zalpha_mul(neg_alpha, zalpha_mul(neg_alpha, neg_alpha)), zalpha_scale(3, neg_alpha)),
        two_rstar,
    )
    require(eval_att == (0, 0, 0, 0), "Sharp attainment root check failed")

    # Exact 8-digit rational bracket for sqrt(5), sin(pi/5), mu_* = (1-sin(pi/5))/2, mu_ico = (5-sqrt(5))/10
    s_scale = 100000000
    s5_lo = 223606797
    s5_hi = 223606797 if fault == "M03_sqrt5_upper_tighten" else 223606798
    require(s5_lo * s5_lo < 5 * s_scale * s_scale < s5_hi * s5_hi, "sqrt(5) bracket failed")

    # d = (5 - sqrt(5))/8 in (d_lo_num / 8e8, d_hi_num / 8e8)
    d_lo_num = 5 * s_scale - s5_hi
    d_hi_num = 5 * s_scale - s5_lo
    a_lo = 58778526 if fault == "M04_sin_pi5_lower_tighten" else 58778525
    a_hi = 58778526
    require(8 * a_lo * a_lo < d_lo_num * s_scale, "sin(pi/5) lower bracket failed")
    require(d_hi_num * s_scale < 8 * a_hi * a_hi, "sin(pi/5) upper bracket failed")

    mu_sharp_lo = Fraction(s_scale - a_hi, 2 * s_scale)
    mu_sharp_hi = Fraction(s_scale - a_lo, 2 * s_scale)
    mu_ico_lo = Fraction(5 * s_scale - s5_hi, 10 * s_scale)
    mu_ico_hi = Fraction(5 * s_scale - s5_lo, 10 * s_scale)
    gtz_general = Fraction(1, 6)
    evko_bound = Fraction(9, 50)
    require(gtz_general < evko_bound < mu_sharp_lo < mu_sharp_hi < mu_ico_lo < mu_ico_hi,
            "Strict floor ordering failed")

    sharp_lift_lo = 6 * mu_sharp_lo - 1  # (mu_sharp_lo - 1/6) / (1/6)
    ico_lift_lo = 6 * mu_ico_lo - 1
    require(sharp_lift_lo > Fraction(236644, 1000000), "Sharp lift < 23.6644%")
    require(ico_lift_lo > Fraction(658359, 1000000), "Ico lift < 65.8359%")

    # Exact 4x4 paired hollow block determinant identity on concrete witness
    m_v, n_v, x_v, y_v, z_v, w_v = 3, 5, 2, -7, 11, 13
    B4 = [
        [0, m_v, x_v, y_v],
        [m_v, 0, z_v, w_v],
        [x_v, z_v, 0, n_v],
        [y_v, w_v, n_v, 0],
    ]
    det_b4 = det4_int(B4)
    cross_sign = 2 if fault == "M16_paired_4x4_det_sign" else -2
    formula_b4 = (m_v * n_v) ** 2 + (x_v * w_v - y_v * z_v) ** 2 + cross_sign * m_v * n_v * (x_v * w_v + y_v * z_v)
    require(det_b4 == formula_b4, "4x4 paired hollow block determinant identity failed")

    # Witness A3a: Exact Rational FWHT 8x4 frame (columns {0, 1, 2, 4} of H_8)
    chars = (0, 1, 2, 4)
    V_fwht8 = []
    for x in range(8):
        row = []
        for c in chars:
            parity = (x & c).bit_count() & 1
            row.append(-1 if parity else 1)
        V_fwht8.append(row)
    VtV8 = mat_mul_int(mat_transpose(V_fwht8), V_fwht8)
    for i in range(4):
        for j in range(4):
            require(VtV8[i][j] == (8 if i == j else 0), "V_fwht8^T V_fwht8 != 8 I_4")
    VVt8 = mat_mul_int(V_fwht8, mat_transpose(V_fwht8))
    for i in range(8):
        require(VVt8[i][i] == 4, "V_fwht8 row norm != 4")
    # Integer scaled hollow involution K_8 = 2 * M_{8,4} = (1/2) V V^T - 2 I_8
    K8 = []
    for i in range(8):
        row = []
        for j in range(8):
            require(VVt8[i][j] % 2 == 0, "VVt8 entry not even")
            row.append(VVt8[i][j] // 2 - (2 if i == j else 0))
        K8.append(row)
    if fault == "M06_fwht8_k8_involution_break":
        K8[0][1] = 0
        K8[1][0] = 0
    require(K8 == mat_transpose(K8), "K8 not symmetric")
    require(all(K8[i][i] == 0 for i in range(8)), "K8 not hollow")
    K8_sq = mat_mul_int(K8, K8)
    for i in range(8):
        for j in range(8):
            require(K8_sq[i][j] == (4 if i == j else 0), "K8^2 != 4 I_8")
    fwht8_scale_sq = K8_sq[0][0]
    fwht8_scale = math.isqrt(fwht8_scale_sq)
    require(fwht8_scale * fwht8_scale == fwht8_scale_sq, "K8 scale not square")

    # Contiguous block S_blk = {0,1,2,3} has null vector v = (1, -1, -1, 1) with K8[S_blk] v = -2 v
    S_blk = (0, 1, 2, 3)
    K8_blk = submatrix(K8, S_blk)
    v_null = [1, -1, -1, 1]
    kv = [sum(K8_blk[i][j] * v_null[j] for j in range(4)) for i in range(4)]
    require(kv == [-fwht8_scale * x for x in v_null], "FWHT contiguous block null eigenvector check failed")
    lam_blk_q = Fraction(sum(v_null[i] * kv[i] for i in range(4)), sum(x * x for x in v_null))
    fwht8_blk_smin_sq = (1 + lam_blk_q / fwht8_scale) / 2

    # Even-parity subset S_even = {0,3,5,6} and complement S_odd = {1,2,4,7} give K8[S] = 0 -> smin^2 = 1/2
    S_even = (0, 3, 5, 6)
    S_odd = (1, 2, 4, 7)
    K8_even = submatrix(K8, S_even)
    K8_odd = submatrix(K8, S_odd)
    require(all(K8_even[i][j] == 0 for i in range(4) for j in range(4)), "K8_even != 0")
    require(all(K8_odd[i][j] == 0 for i in range(4) for j in range(4)), "K8_odd != 0")
    v_even = [1, 0, 0, 0]
    ke = [sum(K8_even[i][j] * v_even[j] for j in range(4)) for i in range(4)]
    lam_even_q = Fraction(sum(v_even[i] * ke[i] for i in range(4)), sum(x * x for x in v_even))
    fwht8_even_smin_sq = (1 + lam_even_q / fwht8_scale) / 2

    # Check all C(8,4)/2 = 35 complementary pairs of K8: coupled block involution + det4(S) == det4(S^c)
    fwht8_comp_pairs = 0
    fwht8_zero_blocks = 0
    all8 = set(range(8))
    for S in itertools.combinations(range(8), 4):
        Sc = tuple(sorted(all8 - set(S)))
        A = submatrix(K8, S)
        D = submatrix(K8, Sc)
        B = [[K8[i][j] for j in Sc] for i in S]
        Bt = mat_transpose(B)
        A2_BBt = mat_add_int(mat_mul_int(A, A), mat_mul_int(B, Bt))
        AB_BD = mat_add_int(mat_mul_int(A, B), mat_mul_int(B, D))
        for i in range(4):
            for j in range(4):
                require(A2_BBt[i][j] == (4 if i == j else 0), "K8 block A^2+BB^T != 4I")
                require(AB_BD[i][j] == 0, "K8 block AB+BD != 0")
        require(frob_sq_int(A) == frob_sq_int(D), "K8 complementary frobSq mismatch")
        require(det4_int(A) == det4_int(D), "K8 complementary det4 mismatch")
        if all(A[i][j] == 0 for i in range(4) for j in range(4)):
            fwht8_zero_blocks += 1
        if S < Sc:
            fwht8_comp_pairs += 1
    require(fwht8_comp_pairs == 35 and fwht8_zero_blocks == 2, "FWHT8 counts mismatch")

    # Witness A3b: Pythagorean 4x2 hollow involution K_4 = 5 * M_{4,2}
    K4 = [
        [0, 3, 4, 0],
        [3, 0, 0, -4],
        [4, 0, 0, 3],
        [0, -4, 3, 0],
    ]
    if fault == "M07_pyth4_k4_involution_break":
        K4[0][1] = 2
        K4[1][0] = 2
    require(K4 == mat_transpose(K4), "K4 not symmetric")
    require(all(K4[i][i] == 0 for i in range(4)), "K4 not hollow")
    K4_sq = mat_mul_int(K4, K4)
    for i in range(4):
        for j in range(4):
            require(K4_sq[i][j] == (25 if i == j else 0), "K4^2 != 25 I_4")
    pyth4_scale_sq = K4_sq[0][0]
    pyth4_scale = math.isqrt(pyth4_scale_sq)
    require(pyth4_scale * pyth4_scale == pyth4_scale_sq, "K4 scale not square")
    K4_01 = submatrix(K4, (0, 1))
    K4_23 = submatrix(K4, (2, 3))
    K4_03 = submatrix(K4, (0, 3))
    require(K4_03 == [[0, 0], [0, 0]], "K4[{0,3}] != 0")
    require(det2_int(K4_01) == -9, "K4[{0,1}] det != -9")
    require(det2_int(K4_23) == -9, "K4[{2,3}] det != -9")
    v_p01 = [1, -1]
    kp01 = [sum(K4_01[i][j] * v_p01[j] for j in range(2)) for i in range(2)]
    require(kp01 == [-3 * x for x in v_p01], "K4[{0,1}] min eigenvector check failed")
    lam_p01_q = Fraction(sum(v_p01[i] * kp01[i] for i in range(2)), sum(x * x for x in v_p01))
    pyth4_01_smin_sq = (1 + lam_p01_q / pyth4_scale) / 2
    v_p03 = [1, 0]
    kp03 = [sum(K4_03[i][j] * v_p03[j] for j in range(2)) for i in range(2)]
    lam_p03_q = Fraction(sum(v_p03[i] * kp03[i] for i in range(2)), sum(x * x for x in v_p03))
    pyth4_03_smin_sq = (1 + lam_p03_q / pyth4_scale) / 2

    return {
        "icosahedral_etf_6x3": {
            "conference_sq_scalar": conf_sq_scalar,
            "triples_total": pos_triples + neg_triples,
            "triples_pos_det": pos_triples,
            "triples_neg_det": neg_triples,
            "complementary_pairs_verified": comp_pairs_ok,
            "sigma_min_sq_bracket": [frac_str(mu_ico_lo), frac_str(mu_ico_hi)],
            "lift_over_one_sixth_lower": frac_str(ico_lift_lo),
        },
        "sharp_pentagram_6x3": {
            "zalpha_minpoly_residual": list(minpoly_res),
            "sqrt5_sq": sqrt5_sq_a[0],
            "pythagorean_sum_4c2_4r2": pyth_pent[0],
            "attainment_root_residual": list(eval_att),
            "sin_pi_over_5_bracket": [
                frac_str(Fraction(a_lo, s_scale)),
                frac_str(Fraction(a_hi, s_scale)),
            ],
            "sigma_min_sq_floor_bracket": [frac_str(mu_sharp_lo), frac_str(mu_sharp_hi)],
            "lift_over_one_sixth_lower": frac_str(sharp_lift_lo),
            "paired_4x4_block_det": det_b4,
        },
        "fwht_8x4_and_pyth_4x2": {
            "fwht8_scale_sq": fwht8_scale_sq,
            "fwht8_complementary_pairs_verified": fwht8_comp_pairs,
            "fwht8_zero_block_count": fwht8_zero_blocks,
            "fwht8_block_0123_sigma_min_sq": frac_str(fwht8_blk_smin_sq),
            "fwht8_even_0356_sigma_min_sq": frac_str(fwht8_even_smin_sq),
            "pyth4_scale_sq": pyth4_scale_sq,
            "pyth4_block_01_sigma_min_sq": frac_str(pyth4_01_smin_sq),
            "pyth4_block_03_sigma_min_sq": frac_str(pyth4_03_smin_sq),
        },
    }


# ---------------------------------------------------------------------------
# Family B: Non-Commuting Mixed-Discriminant vs Bethe/Diagonal Capacity Gap
# ---------------------------------------------------------------------------

def verify_family_b(fault=None):
    # Witness B1: Exact #1707 n=2 non-commuting blowup family over Z[sqrt(3)]
    P4 = [[(4, 0), (0, 0)], [(0, 0), (0, 0)]]
    R4 = [[(3, 0), (0, 1)], [(0, 1), (1, 0)]]
    if fault == "M09_n2_projector_r4_corrupt":
        R4 = [[(3, 0), (0, 2)], [(0, 2), (1, 0)]]
    require(P4[0][1] == P4[1][0], "P4 not symmetric")
    require(R4[0][1] == R4[1][0], "R4 not symmetric")
    P4_sq = mat_mul_qext(P4, P4, 3)
    R4_sq = mat_mul_qext(R4, R4, 3)
    for i in range(2):
        for j in range(2):
            require(P4_sq[i][j] == qext_scale(4, P4[i][j]), "P4^2 != 4 P4")
            require(R4_sq[i][j] == qext_scale(4, R4[i][j]), "R4^2 != 4 R4")
    require(det2_qext(P4, 3) == (0, 0) and det2_qext(R4, 3) == (0, 0), "Projector det != 0")
    Delta4 = mat_sub_qext(R4, P4)
    require(qext_add(Delta4[0][0], Delta4[1][1]) == (0, 0), "tr(R4 - P4) != 0")
    Delta4_sq = mat_mul_qext(Delta4, Delta4, 3)
    for i in range(2):
        for j in range(2):
            require(Delta4_sq[i][j] == ((4, 0) if i == j else (0, 0)), "(R4 - P4)^2 != 4 I")

    # Parametric sweep k in {1, 2, 4, 8, 12, 16}, d = 4*k^2, eps = 1/d, 2*exp(M) = 1/k
    blowup_sweep = []
    headline_eps = None
    headline_d2 = None
    headline_two_exp_m = None
    headline_gap = None
    headline_ratio = None
    gl2_det_sq = None
    for k in (1, 2, 4, 8, 12, 16):
        d = 4 * k * k
        # Scaled by 4*d: A1_s = (d - 1) * P4 + 4 * I, A2_s = (d - 1) * R4 + 4 * I
        A1_s = [
            [
                qext_add(qext_scale(d - 1, P4[i][j]), (4, 0) if i == j else (0, 0))
                for j in range(2)
            ]
            for i in range(2)
        ]
        A2_s = [
            [
                qext_add(qext_scale(d - 1, R4[i][j]), (4, 0) if i == j else (0, 0))
                for j in range(2)
            ]
            for i in range(2)
        ]
        require(A1_s == [[(4 * d, 0), (0, 0)], [(0, 0), (4, 0)]], f"A1_s closed form mismatch at k={k}")
        require(
            A2_s == [[(3 * d + 1, 0), (0, d - 1)], [(0, d - 1), (d + 3, 0)]],
            f"A2_s closed form mismatch at k={k}",
        )
        require(det2_qext(A1_s, 3) == (16 * d, 0), f"det(A1) mismatch at k={k}")
        require(det2_qext(A2_s, 3) == (16 * d, 0), f"det(A2) mismatch at k={k}")
        comm = mat_sub_qext(mat_mul_qext(A1_s, A2_s, 3), mat_mul_qext(A2_s, A1_s, 3))
        expected_c = (0, 4 * (d - 1) * (d - 1))
        require(comm[0][1] == expected_c and comm[1][0] == qext_neg(expected_c),
                f"Commutator mismatch at k={k}")
        md_s = mixed_disc2_qext(A1_s, A2_s, 3)
        # Verify inclusion-exclusion matches explicit formula
        md_ie = qext_sub(
            qext_sub(det2_qext(mat_add_qext(A1_s, A2_s), 3), det2_qext(A1_s, 3)),
            det2_qext(A2_s, 3),
        )
        require(md_s == md_ie, f"2x2 inclusion-exclusion mismatch at k={k}")
        require(md_s == (4 * (d * d + 6 * d + 1), 0), f"D2 formula mismatch at k={k}")

        D2_q = Fraction(md_s[0], 16 * d * d)
        eps_q = Fraction(1, d)
        two_exp_M_q = Fraction(1, k)
        gap_q = D2_q - two_exp_M_q
        ratio_q = D2_q / two_exp_M_q
        require(4 * ratio_q > k, f"Ratio lower bound failed at k={k}")
        if k >= 4:
            require(gap_q > 0, f"Positive gap failed at k={k}")
        blowup_sweep.append({
            "k": k,
            "eps": frac_str(eps_q),
            "D2": frac_str(D2_q),
            "two_exp_M": frac_str(two_exp_M_q),
            "gap": frac_str(gap_q),
            "ratio": frac_str(ratio_q),
        })
        if k == 8:
            expected_num = 67072 if fault == "M08_n2_headline_numerator" else 67073
            require(D2_q == Fraction(expected_num, 262144), "k=8 D2 != 67073/262144")
            require(two_exp_M_q == Fraction(1, 8), "k=8 2expM != 1/8")
            require(gap_q == Fraction(34305, 262144), "k=8 gap != 34305/262144")
            # Integer congruence matrix invertible over Q: T2 = [[2,1],[1,2]] (det T2 = 3, det^2 = 9)
            T2 = [[(2, 0), (1, 0)], [(1, 0), (2, 0)]]
            T2t = mat_transpose(T2)
            det_t2 = det2_qext(T2, 3)
            require(det_t2[1] == 0 and det_t2[0] == 3, "det(T2) != 3")
            gl2_det_sq = det_t2[0] * det_t2[0]
            expected_gl2_scale = 8 if fault == "M10_gl2_congruence_factor" else gl2_det_sq
            A1_t = mat_mul_qext(mat_mul_qext(T2, A1_s, 3), T2t, 3)
            A2_t = mat_mul_qext(mat_mul_qext(T2, A2_s, 3), T2t, 3)
            md_t = mixed_disc2_qext(A1_t, A2_t, 3)
            require(md_t == qext_scale(expected_gl2_scale, md_s), "GL_2 congruence covariance failed")
            headline_eps = eps_q
            headline_d2 = D2_q
            headline_two_exp_m = two_exp_M_q
            headline_gap = gap_q
            headline_ratio = ratio_q

    # Witness B2: Exact #1702 n=3 non-commuting Householder (1,1,1) rational PSD triple (den = 18)
    B1 = [[10, -2, -2], [-2, 4, 4], [-2, 4, 4]]
    B2 = [[4, -2, 4], [-2, 10, -2], [4, -2, 4]]
    B3 = [[4, 4, -2], [4, 4, -2], [-2, -2, 10]]
    if fault == "M11_householder_sum_break":
        B1 = [[11, -2, -2], [-2, 4, 4], [-2, 4, 4]]
    elif fault == "M12_householder_psd_minor_break":
        B1 = [[10, -7, -2], [-7, 4, 4], [-2, 4, 4]]
    Bs = (B1, B2, B3)
    denom = trace_int(B1)
    for idx, B in enumerate(Bs):
        require(B == mat_transpose(B), f"B{idx+1} not symmetric")
        require(trace_int(B) == 18, f"tr(B{idx+1}) != 18")
        # Exact principal minors >= 0 (PSD certificate for symmetric 3x3)
        require(B[0][0] >= 0 and B[1][1] >= 0 and B[2][2] >= 0, f"B{idx+1} diag < 0")
        m01 = B[0][0] * B[1][1] - B[0][1] * B[1][0]
        m02 = B[0][0] * B[2][2] - B[0][2] * B[2][0]
        m12 = B[1][1] * B[2][2] - B[1][2] * B[2][1]
        require(m01 >= 0 and m02 >= 0 and m12 >= 0, f"B{idx+1} 2x2 principal minor < 0")
        require(det3_int(B) >= 0, f"B{idx+1} det3 < 0")
    B_sum = mat_add_int(mat_add_int(B1, B2), B3)
    for i in range(3):
        for j in range(3):
            require(B_sum[i][j] == (denom if i == j else 0), "B1+B2+B3 != 18 I_3")

    # Verify all 3 pairs are strictly non-commuting
    comm_sq_01 = frob_sq_int(mat_sub_int(mat_mul_int(B1, B2), mat_mul_int(B2, B1)))
    comm_sq_02 = frob_sq_int(mat_sub_int(mat_mul_int(B1, B3), mat_mul_int(B3, B1)))
    comm_sq_12 = frob_sq_int(mat_sub_int(mat_mul_int(B2, B3), mat_mul_int(B3, B2)))
    require(comm_sq_01 > 0 and comm_sq_02 > 0 and comm_sq_12 > 0, "Householder triple commutes")

    # Exact #1702 variance identity: V = sum ||A_i - I/3||_F^2 = 2 - sum Var(K_i)
    frob_sum_18 = sum(frob_sq_int(B) for B in Bs)
    V_18 = frob_sum_18 - denom * denom
    var_sum_18 = sum(2 * e2_3_int(B) for B in Bs)
    expected_var_rhs = 3 if fault == "M13_variance_identity_rhs" else 2
    require(V_18 + var_sum_18 == expected_var_rhs * denom * denom, "Variance identity V + sum Var != 2")
    V_q = Fraction(V_18, denom * denom)
    var_sum_q = Fraction(var_sum_18, denom * denom)
    v_plus_var_q = V_q + var_sum_q
    require(V_q == Fraction(2, 3) and var_sum_q == Fraction(4, 3), "V or var_sum unexpected")

    # Exact D3, diagonal pinched D3, pooled 3! det((A1+A2+A3)/3), and #1702 stability margin
    D3_18 = mixed_disc3_int(B1, B2, B3)
    D3_diag_18 = mixed_disc3_int(diag_pinch_int(B1), diag_pinch_int(B2), diag_pinch_int(B3))
    require(D3_18 == 1944 and D3_diag_18 == 1608, "D3_18 or D3_diag_18 mismatch")
    # S_3 symmetry check
    require(mixed_disc3_int(B2, B1, B3) == D3_18 and mixed_disc3_int(B1, B3, B2) == D3_18,
            "S_3 symmetry failed")

    D3_q = Fraction(D3_18, denom ** 3)
    D3_diag_q = Fraction(D3_diag_18, denom ** 3)
    pooled_det_bsum = det3_int(B_sum)
    pooled_caelis_q = Fraction(6 * pooled_det_bsum, (3 * denom) ** 3)
    require(pooled_caelis_q == Fraction(2, 9), "Pooled 6*det((A1+A2+A3)/3) != 2/9")
    require(pooled_caelis_q < D3_diag_q < D3_q, "Strict 3x3 hierarchy failed")

    # Bapat-Gurvits stability certificate: D3 * (1 - V/50) >= 2/9 => D3 > (2/9) * exp(V/50)
    bg_lhs_q = D3_q * (1 - V_q / 50)
    require(bg_lhs_q == Fraction(74, 225) and bg_lhs_q > pooled_caelis_q,
            "Bapat-Gurvits stability bound failed")

    # Integer congruence matrix invertible over Q: T3 = [[1,1,0],[0,2,1],[0,0,1]] (det = 2, det^2 = 4)
    T3 = [[1, 1, 0], [0, 2, 1], [0, 0, 1]]
    T3t = mat_transpose(T3)
    det_t3 = det3_int(T3)
    require(det_t3 == 2, "det(T3) != 2")
    gl3_det_sq = det_t3 * det_t3
    Bt = [mat_mul_int(mat_mul_int(T3, B), T3t) for B in Bs]
    D3_cong = mixed_disc3_int(Bt[0], Bt[1], Bt[2])
    expected_gl3_scale = det_t3 if fault == "M14_gl3_congruence_factor" else gl3_det_sq
    require(D3_cong == expected_gl3_scale * D3_18, "GL_3 congruence scaling failed")

    # Exact e_1, e_2, e_3 polarization bridge + diagonal permanent check
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    S_test = [[3, 1, -2], [1, 5, 2], [-2, 2, 4]]
    d3_iis = mixed_disc3_int(I3, I3, S_test)
    d3_iss = mixed_disc3_int(I3, S_test, S_test)
    d3_sss = mixed_disc3_int(S_test, S_test, S_test)
    require(d3_iis == 2 * trace_int(S_test), "D3(I,I,S) != 2 e1(S)")
    e2_factor = 3 if fault == "M15_caelis_e2_factor" else 2
    require(d3_iss == e2_factor * e2_3_int(S_test), "D3(I,S,S) != 2 e2(S)")
    require(d3_sss == 6 * det3_int(S_test), "D3(S,S,S) != 6 e3(S)")

    da = [[2, 0, 0], [0, 3, 0], [0, 0, 5]]
    db = [[7, 0, 0], [0, 11, 0], [0, 0, 13]]
    dc = [[17, 0, 0], [0, 19, 0], [0, 0, 23]]
    d3_perm = mixed_disc3_int(da, db, dc)
    a_v, b_v, c_v = (2, 3, 5), (7, 11, 13), (17, 19, 23)
    perm_val = sum(a_v[p[0]] * b_v[p[1]] * c_v[p[2]] for p in itertools.permutations(range(3)))
    require(d3_perm == perm_val, "Diagonal mixedDisc3 != permanent")

    return {
        "noncommuting_n2_blowup": {
            "headline_eps": frac_str(headline_eps),
            "headline_D2": frac_str(headline_d2),
            "headline_two_exp_M": frac_str(headline_two_exp_m),
            "headline_gap": frac_str(headline_gap),
            "headline_ratio": frac_str(headline_ratio),
            "gl2_congruence_det_sq": gl2_det_sq,
            "parametric_sweep": blowup_sweep,
        },
        "householder_n3_psd_triple": {
            "denominator": denom,
            "pairwise_commutator_frob_sq": [comm_sq_01, comm_sq_02, comm_sq_12],
            "frobenius_deviation_V": frac_str(V_q),
            "variance_sum": frac_str(var_sum_q),
            "V_plus_var_sum": frac_str(v_plus_var_q),
            "D3_exact": frac_str(D3_q),
            "D3_diag_pinched": frac_str(D3_diag_q),
            "pooled_caelis_6_det": frac_str(pooled_caelis_q),
            "bapat_gurvits_lhs_D3_times_1_minus_V_over_50": frac_str(bg_lhs_q),
            "gl3_congruence_det_sq": gl3_det_sq,
            "gl3_congruence_scaled_D3_18": D3_cong,
        },
        "caelis_and_permanent_bridges": {
            "D3_I_I_S": d3_iis,
            "D3_I_S_S": d3_iss,
            "D3_S_S_S": d3_sss,
            "diagonal_permanent_3x3": d3_perm,
        },
    }


def build_certificate(fault=None):
    payload = {
        "schema": "hollow_involution_mixed_discriminant_cert_v1",
        "family_a": verify_family_a(fault=fault),
        "family_b": verify_family_b(fault=fault),
    }
    return payload


def canonical_json(payload):
    return json.dumps(payload, sort_keys=True, indent=2, separators=(",", ": ")) + "\n"


def run_single_site_mutation_suite():
    """Live single-site fault injection into the production verifier functions:
    each mutant injects one mathematical corruption directly inside
    verify_family_a / verify_family_b and must raise ValueError matching its
    invariant-specific diagnostic substring."""
    mutants = []
    fault_specs = [
        ("M01_c_ico_asymmetric_sign", "C_ico not symmetric"),
        ("M02_c_ico_sym_involution_break", "C_ico^2 != 5 I"),
        ("M03_sqrt5_upper_tighten", "sqrt(5) bracket failed"),
        ("M04_sin_pi5_lower_tighten", "sin(pi/5) lower bracket failed"),
        ("M05_zalpha_minpoly_const", "ZAlpha minpoly failed"),
        ("M06_fwht8_k8_involution_break", "K8^2 != 4 I_8"),
        ("M07_pyth4_k4_involution_break", "K4^2 != 25 I_4"),
        ("M08_n2_headline_numerator", "k=8 D2 != 67073/262144"),
        ("M09_n2_projector_r4_corrupt", "R4^2 != 4 R4"),
        ("M10_gl2_congruence_factor", "GL_2 congruence covariance failed"),
        ("M11_householder_sum_break", "tr(B1) != 18"),
        ("M12_householder_psd_minor_break", "B1 2x2 principal minor < 0"),
        ("M13_variance_identity_rhs", "Variance identity V + sum Var != 2"),
        ("M14_gl3_congruence_factor", "GL_3 congruence scaling failed"),
        ("M15_caelis_e2_factor", "D3(I,S,S) != 2 e2(S)"),
        ("M16_paired_4x4_det_sign", "4x4 paired hollow block determinant identity failed"),
    ]
    for name, expected_diag in fault_specs:
        try:
            build_certificate(fault=name)
        except ValueError as exc:
            msg = str(exc)
            if expected_diag not in msg:
                raise RuntimeError(
                    f"MUTANT {name} raised wrong diagnostic: got {msg!r}, expected substring {expected_diag!r}"
                ) from exc
            mutants.append((name, "KILLED"))
            continue
        raise RuntimeError(f"SURVIVING MUTANT: {name}")
    return mutants


def main():
    parser = argparse.ArgumentParser(description="Exact-Q verifier for hollow-involution & mixed-discriminant study")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="Emit canonical JSON certificate to stdout")
    mode.add_argument("--write", type=str, default=None, help="Write canonical JSON certificate to path")
    mode.add_argument("--verify", type=str, default=None, help="Verify byte-identical match against certificate JSON file")
    mode.add_argument("--mutate", action="store_true", help="Run 16-mutant live fault-injection suite")
    args = parser.parse_args()

    if args.write is not None and not args.write.strip():
        parser.error("--write requires a non-empty file path")
    if args.verify is not None and not args.verify.strip():
        parser.error("--verify requires a non-empty file path")

    payload = build_certificate()
    text = canonical_json(payload)
    raw = text.encode("utf-8")
    digest = hashlib.sha256(raw).hexdigest()

    if args.mutate:
        results = run_single_site_mutation_suite()
        killed = sum(1 for _, status in results if status == "KILLED")
        require(killed == len(results), "Not all mutants killed")
        print(f"MUTATION_SUITE_PASS {killed}/{len(results)} killed (0 survivors)")
        return

    if args.write is not None:
        Path(args.write).write_bytes(raw)
        print(f"EXACT_Q_WRITE_PASS sha256={digest}")
        return

    if args.verify is not None:
        expected = Path(args.verify).read_bytes()
        require(raw == expected, f"Certificate mismatch against {args.verify}")
        print(f"EXACT_Q_VERIFY_PASS sha256={digest}")
        return

    if args.json:
        sys.stdout.write(text)
    else:
        print(f"EXACT_Q_PASS sha256={digest}")


if __name__ == "__main__":
    main()
