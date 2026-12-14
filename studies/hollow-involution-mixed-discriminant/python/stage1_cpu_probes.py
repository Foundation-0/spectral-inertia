#!/usr/bin/env python3
"""Deterministic Stage-1 CPU empirical kill-gate probes for the hollow-involution
and non-commuting mixed-discriminant study.

Probe 1 (Hollow-Involution Conditioning Lift):
  Tests whether hollow-involution complementarity (M = 2 U U^T - I_{2r},
  spec(M[S^c, S^c]) = -spec(M[S, S])) lifts submatrix conditioning sigma_min^2(U_S)
  by >= 5% over contiguous-block and candidate-Gram-matched random baselines on
  equal-norm tight frames (GHA Haar-like equal-norm frames and spiked-outlier
  FWHT frames). Every candidate submatrix conditioning score uses a Gram
  eigendecomposition of U_S^T U_S (2 candidate Gram eigendecompositions each for
  blk_comp, rnd2best, and HI_2eval); HI_2eval additionally forms the dense
  2r x 2r coherence matrix (O(n^2 r) for M = 2 U U^T - I_{2r}, or exact integer
  K = V V^T - r I_{2r} on FWHT) and performs an O(n^2) greedy 2-partition sweep.
  On FWHT, greedy 2-partition coherence costs are computed in exact integer
  arithmetic from the unrotated Sylvester Hadamard columns with deterministic
  tie-breaking, and final selection between complementary halves prefers S when
  Gram scores tie within 1e-12.

Probe 2 (Non-Commuting Mixed-Discriminant Gap vs Pooled-Basis Pinching Error):
  Tests whether Bethe / congruence-duality mixed-discriminant gaps correlate
  (Pearson r >= 0.25) with pooled-basis diagonal-pinching error (DRQ surrogate),
  pooled determinant discrepancy, and commutator Frobenius norm on non-commuting
  positive definite matrix pairs, alongside a sample-by-sample spectrum-matched
  commuting null and a 100-seed stability sweep. Reports the raw uncoupled Bethe
  gap (honest falsification), the coupled gap log D_2 - M (which does not vanish
  on commuting inputs), and the exact congruence-duality gap Gamma(A) - M(A) from
  #1707 Theorem 2 (which vanishes identically iff [A_1, A_2] = 0).

Requires NumPy (`pip install numpy`). Zero GPU usage; deterministic PRNG seed.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import sys

try:
    import numpy as np
except ImportError as exc:
    sys.stderr.write(f"stage1_cpu_probes.py requires numpy: {exc}\n")
    sys.exit(2)


MAX_SPD_COND = 1e8


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"Probe invariant failed: {msg}")


def _require_real_numeric_array(arr: np.ndarray, label: str) -> None:
    require(isinstance(arr, np.ndarray), f"{label} must be an ndarray")
    require(
        arr.dtype.kind in ("i", "u", "f"),
        f"{label} must have a real numeric dtype (int/uint/float), got {arr.dtype}",
    )
    require(bool(np.all(np.isfinite(arr))), f"{label} contains non-finite entries")


def _require_int_array(arr: np.ndarray, label: str) -> None:
    require(isinstance(arr, np.ndarray), f"{label} must be an ndarray")
    require(
        arr.dtype.kind in ("i", "u"),
        f"{label} must have an integer dtype (int/uint), got {arr.dtype}",
    )


def _as_finite_float64(arr: np.ndarray, label: str) -> np.ndarray:
    _require_real_numeric_array(arr, label)
    with np.errstate(over="ignore", invalid="ignore"):
        out = np.asarray(arr, dtype=np.float64)
    require(bool(np.all(np.isfinite(out))), f"{label} is not finite in float64")
    return out


def hadamard_int(n: int) -> np.ndarray:
    """Exact integer Sylvester Hadamard matrix of power-of-two order n."""
    require(n >= 1 and (n & (n - 1)) == 0, f"n={n} not power of two")
    H = np.array([[1]], dtype=np.int64)
    while H.shape[0] < n:
        H = np.block([[H, H], [H, -H]])
    return H


def is_full_rank_int(mat: np.ndarray) -> bool:
    """Exact Gaussian elimination over Q on a square integer matrix."""
    _require_int_array(mat, "matrix")
    require(mat.ndim == 2, "matrix must be a 2D ndarray")
    r = int(mat.shape[0])
    require(r >= 1 and mat.shape == (r, r), f"matrix must be nonempty square, got {mat.shape}")
    A = [[Fraction(int(mat[i, j])) for j in range(r)] for i in range(r)]
    for col in range(r):
        piv = None
        for row in range(col, r):
            if A[row][col] != 0:
                piv = row
                break
        if piv is None:
            return False
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for row in range(col + 1, r):
            if A[row][col] != 0:
                fac = A[row][col] / pv
                for k in range(col, r):
                    A[row][k] -= fac * A[col][k]
    return True


def make_equal_norm_tight_frame(n: int, r: int, rng: np.random.Generator, iters: int = 1200) -> np.ndarray:
    """Alternating projection onto {U^T U = I_r} intersect {||u_i||^2 = r/n}."""
    A = rng.standard_normal((n, r))
    U, _ = np.linalg.qr(A)
    target_norm = math.sqrt(r / n)
    for _ in range(iters):
        norms = np.linalg.norm(U, axis=1, keepdims=True)
        norms = np.where(norms > 1e-15, norms, 1.0)
        U = U * (target_norm / norms)
        # Polar projection to nearest orthonormal-column matrix
        W, _, Vt = np.linalg.svd(U, full_matrices=False)
        U = W @ Vt
        if float(np.max(np.abs(np.sum(U * U, axis=1) - r / n))) < 1e-12:
            break
    return U


def make_spiked_fwht_frame(r: int, rng: np.random.Generator) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Equal-norm 2r x r tight frame from Sylvester Hadamard columns with
    structured contiguous-block coherence (spiked Walsh-Hadamard block).

    Returns (U, V_int, K_int) where V_int has exact +-1 entries and
    K_int = V_int @ V_int.T - r * I_{2r} equals r * M identically in Z.
    """
    n = 2 * r
    H_int = hadamard_int(n)
    # Choose r columns: first k_low natural-order Sylvester columns (creates
    # contiguous-block coherence), remaining r - k_low sampled without replacement
    # from the rest, then orthogonally rotate columns.
    k_low = max(1, r // 2)
    low_cols = list(range(k_low))
    rem_cols = list(range(k_low, n))
    chosen_rem = list(rng.choice(rem_cols, size=r - k_low, replace=False))
    cols = low_cols + chosen_rem
    V_int = H_int[:, cols]
    K_int = V_int @ V_int.T - r * np.eye(n, dtype=np.int64)
    Q, _ = np.linalg.qr(rng.standard_normal((r, r)))
    U = (V_int.astype(np.float64) / math.sqrt(n)) @ Q
    return U, V_int, K_int


def sigma_min_sq(U: np.ndarray, S: list[int]) -> float:
    """Smallest squared singular value via Gram eigendecomposition of U_S^T U_S."""
    U_f = _as_finite_float64(U, "U")
    require(U_f.ndim == 2, "U must be a 2D ndarray")
    n, r = int(U_f.shape[0]), int(U_f.shape[1])
    require(r >= 1 and n >= r, f"invalid frame shape {U_f.shape}")
    require(len(S) == r, f"subset size {len(S)} != rank {r}")
    idx_list: list[int] = []
    for idx in S:
        require(
            isinstance(idx, (int, np.integer)) and not isinstance(idx, (bool, np.bool_, np.timedelta64)),
            f"subset index must be integer, got {type(idx).__name__}",
        )
        iv = int(idx)
        require(0 <= iv < n, f"subset index {iv} out of range [0, {n})")
        idx_list.append(iv)
    require(len(set(idx_list)) == r, "subset S contains duplicate row indices")
    Us = U_f[idx_list, :]
    with np.errstate(over="ignore", invalid="ignore"):
        G = Us.T @ Us
    require(bool(np.all(np.isfinite(G))), "Gram matrix U_S^T U_S overflowed float64")
    evals = np.linalg.eigvalsh(G)
    require(bool(np.all(np.isfinite(evals))), "Gram eigenvalues not finite")
    return float(max(0.0, evals[0]))


def hollow_involution_greedy_2eval(
    M: np.ndarray, U: np.ndarray, M_cost_int: np.ndarray | None = None
) -> tuple[float, list[int]]:
    """Deterministic greedy 2-partition minimizing within-block Frobenius energy
    ||M[S, S]||_F^2 + ||M[S^c, S^c]||_F^2, then evaluating both S and S^c
    (2 Gram eigendecompositions; plus O(n^2) partition sweep).

    When M_cost_int is supplied (exact integer-scaled r * M), entries are
    checked for overflow-free int64 squaring and summation, with deterministic
    tie-breaking (ties go to S, which contains row 0). Final half selection uses
    Gram eigendecompositions and prefers S whenever v_S and v_Sc agree within 1e-12.
    """
    M_f64 = _as_finite_float64(M, "M")
    require(M_f64.ndim == 2, "M must be a 2D ndarray")
    n = int(M_f64.shape[0])
    require(n >= 2 and n % 2 == 0 and M_f64.shape == (n, n), f"M must be even square, got {M_f64.shape}")
    r = n // 2
    U_f64 = _as_finite_float64(U, "U")
    require(U_f64.shape == (n, r), f"U shape {U_f64.shape} != {(n, r)}")
    M_i64: np.ndarray | None = None
    if M_cost_int is not None:
        _require_int_array(M_cost_int, "M_cost_int")
        require(M_cost_int.shape == (n, n), "M_cost_int must be an (n, n) integer ndarray")
        max_abs = max(abs(int(np.min(M_cost_int))), abs(int(np.max(M_cost_int))))
        require(
            r * max_abs * max_abs <= (1 << 63) - 1,
            f"M_cost_int squared accumulation may overflow int64 (r={r}, max_abs={max_abs})",
        )
        M_i64 = np.asarray(M_cost_int, dtype=np.int64)
    S: list[int] = [0]
    Sc: list[int] = []
    if M_i64 is not None:
        C2_int = M_i64 * M_i64
        for i in range(1, n):
            if len(S) == r:
                Sc.append(i)
                continue
            if len(Sc) == r:
                S.append(i)
                continue
            cost_S = int(np.sum(C2_int[i, S], dtype=np.int64)) if S else 0
            cost_Sc = int(np.sum(C2_int[i, Sc], dtype=np.int64)) if Sc else 0
            if cost_S <= cost_Sc:
                S.append(i)
            else:
                Sc.append(i)
    else:
        with np.errstate(over="ignore", invalid="ignore"):
            M2 = M_f64 * M_f64
        require(bool(np.all(np.isfinite(M2))), "M squared entries overflowed float64")
        for i in range(1, n):
            if len(S) == r:
                Sc.append(i)
                continue
            if len(Sc) == r:
                S.append(i)
                continue
            cost_S = float(np.sum(M2[i, S])) if S else 0.0
            cost_Sc = float(np.sum(M2[i, Sc])) if Sc else 0.0
            require(math.isfinite(cost_S) and math.isfinite(cost_Sc), "greedy partition cost overflowed float64")
            if cost_S <= cost_Sc:
                S.append(i)
            else:
                Sc.append(i)
    v_S = sigma_min_sq(U_f64, S)
    v_Sc = sigma_min_sq(U_f64, Sc)
    return (v_S, S) if v_S >= v_Sc - 1e-12 else (v_Sc, Sc)


def run_probe_1(seed: int = 20261213, trials: int = 100) -> dict:
    require(trials >= 1, f"Probe 1 trials must be >= 1, got {trials}")
    rng = np.random.default_rng(seed)
    regimes = [
        ("GHA_equal_norm", [3, 4, 8, 16]),
        ("FWHT_spiked_outlier", [4, 8, 16]),
    ]
    results = {}
    max_frame_err = 0.0
    max_hollow_err = 0.0
    max_spec_refl_err = 0.0
    all_pass = True

    for family, rs in regimes:
        fam_res = {}
        for r in rs:
            n = 2 * r
            blk = list(range(r))
            blkc = list(range(r, n))
            s_blk, s_blk_comp, s_rnd1, s_rnd2, s_hi2 = [], [], [], [], []
            ns_blk, ns_comp, ns_r2, ns_hi = 0, 0, 0, 0
            for _ in range(trials):
                V_int: np.ndarray | None = None
                K_int: np.ndarray | None = None
                if family == "GHA_equal_norm":
                    U = make_equal_norm_tight_frame(n, r, rng)
                else:
                    U, V_int, K_int = make_spiked_fwht_frame(r, rng)

                # Verify frame, direct hollowness, and involution accuracy
                gram_err = float(np.max(np.abs(U.T @ U - np.eye(r))))
                row_err = float(np.max(np.abs(np.sum(U * U, axis=1) - 0.5)))
                M = 2.0 * (U @ U.T) - np.eye(n)
                hollow_err = float(np.max(np.abs(np.diag(M))))
                inv_err = float(np.max(np.abs(M @ M - np.eye(n))))
                max_hollow_err = max(max_hollow_err, hollow_err)
                max_frame_err = max(max_frame_err, gram_err, row_err, hollow_err, inv_err)

                if K_int is not None:
                    # Confirm exact integer K_int matches r * M to floating precision
                    k_err = float(np.max(np.abs(K_int.astype(np.float64) / float(r) - M)))
                    require(k_err < 1e-11, f"FWHT exact K_int mismatch: {k_err}")

                v_blk = sigma_min_sq(U, blk)
                v_blkc = sigma_min_sq(U, blkc)
                if v_blk >= v_blkc:
                    v_comp, s_comp_idx = v_blk, blk
                else:
                    v_comp, s_comp_idx = v_blkc, blkc

                p1 = sorted(rng.choice(n, size=r, replace=False).tolist())
                p2 = sorted(rng.choice(n, size=r, replace=False).tolist())
                v_r1 = sigma_min_sq(U, p1)
                v_r2_cand = sigma_min_sq(U, p2)
                if v_r1 >= v_r2_cand:
                    v_r2, s_r2_idx = v_r1, p1
                else:
                    v_r2, s_r2_idx = v_r2_cand, p2

                v_hi, s_hi_idx = hollow_involution_greedy_2eval(M, U, M_cost_int=K_int)

                # Verify complementary spectral reflection spec(M[Sc]) = -spec(M[S])
                # across every evaluated partition (contiguous, both random draws, greedy)
                for part in (blk, p1, p2, s_hi_idx):
                    part_set = set(part)
                    comp = [idx for idx in range(n) if idx not in part_set]
                    ev_S = np.sort(np.linalg.eigvalsh(M[np.ix_(part, part)]))
                    ev_Sc = np.sort(-np.linalg.eigvalsh(M[np.ix_(comp, comp)]))
                    max_spec_refl_err = max(max_spec_refl_err, float(np.max(np.abs(ev_S - ev_Sc))))

                if V_int is not None:
                    # Exact rational Gaussian elimination for FWHT nonsingularity
                    b_ok = is_full_rank_int(V_int[blk, :])
                    c_ok = is_full_rank_int(V_int[s_comp_idx, :])
                    r2_ok = is_full_rank_int(V_int[s_r2_idx, :])
                    hi_ok = is_full_rank_int(V_int[s_hi_idx, :])
                    # Cross-check exact rank against floating threshold
                    require(b_ok == (v_blk > 1e-12), "FWHT blk rank/sigma_min_sq mismatch")
                    require(c_ok == (v_comp > 1e-12), "FWHT comp rank/sigma_min_sq mismatch")
                    require(r2_ok == (v_r2 > 1e-12), "FWHT rnd2 rank/sigma_min_sq mismatch")
                    require(hi_ok == (v_hi > 1e-12), "FWHT HI rank/sigma_min_sq mismatch")
                else:
                    b_ok = v_blk > 1e-12
                    c_ok = v_comp > 1e-12
                    r2_ok = v_r2 > 1e-12
                    hi_ok = v_hi > 1e-12

                ns_blk += int(b_ok)
                ns_comp += int(c_ok)
                ns_r2 += int(r2_ok)
                ns_hi += int(hi_ok)

                s_blk.append(v_blk)
                s_blk_comp.append(v_comp)
                s_rnd1.append(v_r1)
                s_rnd2.append(v_r2)
                s_hi2.append(v_hi)

            m_blk = float(np.mean(s_blk))
            m_comp = float(np.mean(s_blk_comp))
            m_r1 = float(np.mean(s_rnd1))
            m_r2 = float(np.mean(s_rnd2))
            m_hi2 = float(np.mean(s_hi2))

            lift_comp_pct = 100.0 * (m_comp - m_blk) / m_blk if m_blk > 1e-12 else None
            lift_hi_vs_r2_pct = 100.0 * (m_hi2 - m_r2) / m_r2 if m_r2 > 1e-12 else None
            lift_hi_vs_blk_pct = 100.0 * (m_hi2 - m_blk) / m_blk if m_blk > 1e-12 else None

            hi_pass = (lift_hi_vs_r2_pct is not None and lift_hi_vs_r2_pct >= 5.0) and (
                (lift_hi_vs_blk_pct is None and m_hi2 > 0.0)
                or (lift_hi_vs_blk_pct is not None and lift_hi_vs_blk_pct >= 5.0)
            )
            comp_pass = lift_comp_pct is not None and lift_comp_pct >= 5.0
            all_pass = all_pass and hi_pass

            fam_res[f"r={r}"] = {
                "n": n,
                "r": r,
                "trials": trials,
                "mean_sigma_min_sq_blk": round(m_blk, 6),
                "mean_sigma_min_sq_blk_comp": round(m_comp, 6),
                "mean_sigma_min_sq_rnd1": round(m_r1, 6),
                "mean_sigma_min_sq_rnd2best": round(m_r2, 6),
                "mean_sigma_min_sq_HI_2eval": round(m_hi2, 6),
                "nonsingular_rate_blk": round(ns_blk / trials, 4),
                "nonsingular_rate_blk_comp": round(ns_comp / trials, 4),
                "nonsingular_rate_rnd2best": round(ns_r2 / trials, 4),
                "nonsingular_rate_HI_2eval": round(ns_hi / trials, 4),
                "lift_blk_comp_vs_blk_pct": round(lift_comp_pct, 2) if lift_comp_pct is not None else None,
                "lift_HI_2eval_vs_rnd2best_pct": round(lift_hi_vs_r2_pct, 2) if lift_hi_vs_r2_pct is not None else None,
                "lift_HI_2eval_vs_blk_pct": round(lift_hi_vs_blk_pct, 2) if lift_hi_vs_blk_pct is not None else None,
                "hi_2eval_clears_5pct_gate": hi_pass,
                "blk_comp_clears_5pct_gate": comp_pass,
            }
        results[family] = fam_res

    require(max_frame_err < 1e-9, f"frame/hollow/involution residual too large: {max_frame_err}")
    require(max_spec_refl_err < 1e-9, f"spectral reflection residual too large: {max_spec_refl_err}")

    gha_comp_pass = all(v["blk_comp_clears_5pct_gate"] for v in results["GHA_equal_norm"].values())
    fwht_comp_pass = all(v["blk_comp_clears_5pct_gate"] for v in results["FWHT_spiked_outlier"].values())

    return {
        "gate_threshold_pct": 5.0,
        "max_frame_involution_residual": float(max_frame_err),
        "max_hollow_residual": float(max_hollow_err),
        "max_spectral_reflection_residual": float(max_spec_refl_err),
        "regimes": results,
        "verdict_HI_2eval_selection": "VERIFIED" if all_pass else "FALSIFIED",
        "verdict_comp_flip_GHA": "VERIFIED" if gha_comp_pass else "FALSIFIED",
        "verdict_comp_flip_FWHT_dyadic_half": "VERIFIED" if fwht_comp_pass else "FALSIFIED_DYADIC_SYMMETRY",
        "verdict": "VERIFIED" if all_pass else "FALSIFIED",
    }


def _require_sym_2x2(A: np.ndarray, label: str) -> np.ndarray:
    A_f = _as_finite_float64(A, label)
    require(A_f.shape == (2, 2), f"{label} must be a (2, 2) ndarray")
    scale = float(np.max(np.abs(A_f)))
    if scale > 0.0:
        A_n = A_f / scale
        diff = float(np.max(np.abs(A_n - A_n.T)))
        require(math.isfinite(diff) and diff <= 1e-12, f"{label} must be symmetric")
    return A_f


def _normalized_spd_eig_2x2(
    A: np.ndarray, label: str, max_cond: float = MAX_SPD_COND
) -> tuple[float, np.ndarray, np.ndarray]:
    """Independently normalize a 2x2 SPD matrix by max-abs entry prior to
    symmetrisation and eigendecomposition, preserving subnormal inputs and
    enforcing an explicit float64 conditioning bound."""
    A_f = _require_sym_2x2(A, label)
    scale = float(np.max(np.abs(A_f)))
    require(scale > 0.0 and math.isfinite(scale), f"{label} not positive definite")
    A_norm = A_f / scale
    A_norm = 0.5 * A_norm + 0.5 * A_norm.T
    evals, evecs = np.linalg.eigh(A_norm)
    require(bool(np.all(np.isfinite(evals))) and bool(np.all(evals > 0.0)), f"{label} not positive definite")
    cond = float(evals[-1] / evals[0])
    require(
        math.isfinite(cond) and cond <= max_cond,
        f"{label} condition number {cond:.3e} exceeds supported float64 accuracy bound ({max_cond:.0e})",
    )
    return scale, evals, evecs


def spd_log_2x2(A: np.ndarray) -> np.ndarray:
    scale, evals, evecs = _normalized_spd_eig_2x2(A, "A")
    log_evals = math.log(scale) + np.log(evals)
    return (evecs * log_evals) @ evecs.T


def mixed_disc_2x2(A1: np.ndarray, A2: np.ndarray) -> float:
    B1 = _as_finite_float64(A1, "A1")
    B2 = _as_finite_float64(A2, "A2")
    require(B1.shape == (2, 2), "A1 must be a (2, 2) ndarray")
    require(B2.shape == (2, 2), "A2 must be a (2, 2) ndarray")
    with np.errstate(over="ignore", invalid="ignore"):
        val = float(B1[0, 0] * B2[1, 1] + B1[1, 1] * B2[0, 0] - B1[0, 1] * B2[1, 0] - B1[1, 0] * B2[0, 1])
    require(math.isfinite(val), "mixed_disc_2x2 overflowed float64")
    return val


def exact_n2_bethe_quantities(A1: np.ndarray, A2: np.ndarray) -> dict:
    """Exact analytic n=2 Bethe & congruence-duality functionals from #1707 bounds.md.

    For n=2, h(p) + h(1-p) = [-p log p + (1-p) log(1-p)] + [-(1-p) log(1-p) + p log p] = 0,
    so tr(h(P)) == 0 for every P in D_2. Hence:
      beta(X)   = max_{P in D_2} tr(P log X) = log lambda_max(X)
      M(A1, A2) = tr(log A2) + lambda_max(log A1 - log A2)
      Gamma(A)  = min_{S>0, det S=1} [beta(S A1 S) + beta(S A2 S)]
                = log(det(A1) * lambda_max(A1^{-1} A2))
    satisfying M(A) <= Gamma(A) <= log D_2(A) <= Gamma(A) + log 2, with
    Gamma(A) == M(A) iff [A1, A2] == 0. (Note: log D_2(A) - M(A) does NOT vanish
    in general on commuting pairs; e.g., at A1 = A2 = I/2, log D_2 - M = log 2.)

    Both matrices are independently normalized by max-abs entry prior to spectral
    evaluation, determinants are evaluated strictly in log space, generalized
    eigenvalues are computed via singular values of diag(w1^{-1/2}) V1^T V2 diag(w2^{1/2}),
    and inputs exceeding MAX_SPD_COND (1e8) are rejected to guarantee float64 accuracy.
    """
    s1, w1, V1 = _normalized_spd_eig_2x2(A1, "A1")
    s2, w2, V2 = _normalized_spd_eig_2x2(A2, "A2")
    log_scale = math.log(s1) + math.log(s2)

    log_w1 = np.log(w1)
    log_w2 = np.log(w2)
    beta_sum_norm = float(log_w1[-1] + log_w2[-1])

    # Orthogonal basis overlap Q = V1^T V2
    Q = V1.T @ V2
    # In V1's eigenbasis, log(A1_norm) - log(A2_norm) = diag(log_w1) - Q diag(log_w2) Q^T
    diff_L = np.diag(log_w1) - (Q * log_w2) @ Q.T
    diff_L = 0.5 * diff_L + 0.5 * diff_L.T
    M_norm = float(log_w2[0] + log_w2[1] + np.linalg.eigvalsh(diff_L)[-1])

    # Stable symmetric-definite generalized eigenvalue without forming A1^{-1/2} A2 A1^{-1/2}:
    # lambda_max(A1_norm^{-1} A2_norm) = sigma_max(diag(w1^{-1/2}) Q diag(w2^{1/2}))^2
    F = (1.0 / np.sqrt(w1))[:, None] * Q * np.sqrt(w2)[None, :]
    svals = np.linalg.svd(F, compute_uv=False)
    smax = float(svals[0])
    require(math.isfinite(smax) and smax > 0.0, "generalized singular value invalid")
    Gamma_norm = float(log_w1[0] + log_w1[1] + 2.0 * math.log(smax))

    # Cancellation-free positive sum for D_2(A1_norm, A2_norm) = tr(A1n)tr(A2n) - tr(A1n A2n)
    c2 = 0.5 * float(Q[0, 0] * Q[0, 0] + Q[1, 1] * Q[1, 1])
    s2_q = 0.5 * float(Q[0, 1] * Q[0, 1] + Q[1, 0] * Q[1, 0])
    D2_norm = float(w1[0] * w2[1] + w1[1] * w2[0]) * c2 + float(w1[0] * w2[0] + w1[1] * w2[1]) * s2_q
    require(D2_norm > 0.0 and math.isfinite(D2_norm), f"mixed discriminant D2_norm invalid: {D2_norm}")
    log_D2_norm = math.log(D2_norm)

    require(M_norm <= Gamma_norm + 1e-12, f"M > Gamma: {M_norm} > {Gamma_norm}")
    require(Gamma_norm <= log_D2_norm + 1e-12, f"Gamma > log D2: {Gamma_norm} > {log_D2_norm}")
    require(log_D2_norm <= Gamma_norm + math.log(2.0) + 1e-12, "log D2 > Gamma + log 2")

    return {
        "log_D2": log_scale + log_D2_norm,
        "beta_sum": log_scale + beta_sum_norm,
        "M": log_scale + M_norm,
        "Gamma": log_scale + Gamma_norm,
        "raw_uncoupled_gap": log_D2_norm - beta_sum_norm,
        "coupled_bethe_gap": log_D2_norm - M_norm,
        "congruence_duality_gap": Gamma_norm - M_norm,
    }


def _center_unit_1d(arr: np.ndarray, label: str) -> np.ndarray:
    _require_real_numeric_array(arr, label)
    require(arr.ndim == 1 and arr.size >= 2, f"{label} must be a 1D ndarray with >= 2 elements")

    if arr.dtype.kind in ("i", "u"):
        # Exact arbitrary-precision integer centering avoids float64 precision loss
        # on large integers (e.g. >= 2^53) and prevents signed-integer overflow.
        vals = [int(v) for v in arr]
        vmin = min(vals)
        vmax = max(vals)
        require(vmin != vmax, f"constant vector {label} encountered in correlation")
        n = len(vals)
        diffs = [v - vmin for v in vals]
        total = sum(diffs)
        c_int = [n * d - total for d in diffs]
        max_c = max(abs(c) for c in c_int)
        require(max_c > 0, f"constant vector {label} encountered in correlation")
        u = np.array([c / max_c for c in c_int], dtype=np.float64)
        nrm = float(np.linalg.norm(u))
        require(nrm > 0.0 and math.isfinite(nrm), f"degenerate norm for {label} in correlation")
        return u / nrm

    # Floating-point path: promote narrow floats (< 64-bit) losslessly to float64,
    # while keeping >= 64-bit floats in their native dtype during origin shift so
    # Sterbenz subtraction preserves all significant bits for nearly equal values.
    work = np.asarray(arr, dtype=np.float64) if arr.dtype.itemsize < 8 else arr
    vmin_f = np.min(work)
    vmax_f = np.max(work)
    require(bool(vmin_f < vmax_f), f"constant vector {label} encountered in correlation")

    if bool(vmin_f >= 0):
        shifted = work - vmin_f
        span = np.max(shifted)
        require(bool(span > 0) and bool(np.isfinite(span)), f"degenerate range for {label} in correlation")
        with np.errstate(over="ignore", invalid="ignore"):
            s = np.asarray(shifted / span, dtype=np.float64)
    elif bool(vmax_f <= 0):
        shifted = work - vmax_f
        span = np.max(np.abs(shifted))
        require(bool(span > 0) and bool(np.isfinite(span)), f"degenerate range for {label} in correlation")
        with np.errstate(over="ignore", invalid="ignore"):
            s = np.asarray(shifted / span, dtype=np.float64)
    else:
        scale = np.maximum(np.abs(vmin_f), np.abs(vmax_f))
        require(bool(scale > 0) and bool(np.isfinite(scale)), f"degenerate scale for {label} in correlation")
        with np.errstate(over="ignore", invalid="ignore"):
            s = np.asarray(work / scale, dtype=np.float64)

    require(bool(np.all(np.isfinite(s))), f"{label} produced non-finite normalized values")
    centered = s - float(np.mean(s))
    c_scale = float(np.max(np.abs(centered)))
    require(c_scale > 0.0 and math.isfinite(c_scale), f"constant vector {label} encountered in correlation")
    u = centered / c_scale
    nrm = float(np.linalg.norm(u))
    require(nrm > 0.0 and math.isfinite(nrm), f"degenerate norm for {label} in correlation")
    return u / nrm


def pearson_r(x: np.ndarray, y: np.ndarray) -> float:
    ux = _center_unit_1d(x, "x")
    uy = _center_unit_1d(y, "y")
    require(ux.size == uy.size, "correlation requires >= 2 paired observations of equal length")
    r = float(np.dot(ux, uy))
    require(math.isfinite(r) and abs(r) <= 1.0 + 1e-12, f"invalid correlation value {r}")
    return max(-1.0, min(1.0, r))


def rankdata_average(a: np.ndarray) -> np.ndarray:
    """Midrank (average rank) for Spearman correlation, preserving exact ties in input dtype."""
    _require_real_numeric_array(a, "a")
    require(a.ndim == 1 and a.size >= 1, "rankdata_average requires a non-empty 1D ndarray")
    n = int(a.size)
    order = np.argsort(a, kind="mergesort")
    sorted_a = a[order]
    ranks = np.empty(n, dtype=np.float64)
    i = 0
    while i < n:
        j = i
        while j + 1 < n and sorted_a[j + 1] == sorted_a[i]:
            j += 1
        avg_rank = 0.5 * (i + j)
        ranks[order[i : j + 1]] = avg_rank
        i = j + 1
    return ranks


def spearman_rho(x: np.ndarray, y: np.ndarray) -> float:
    return pearson_r(rankdata_average(x), rankdata_average(y))


def rot_pd_2x2(lam: float, theta: float) -> np.ndarray:
    c, s = math.cos(theta), math.sin(theta)
    R = np.array([[c, -s], [s, c]], dtype=np.float64)
    return R @ np.diag([1.0 - lam, lam]) @ R.T


def sample_trace1_pd_params(rng: np.random.Generator) -> tuple[float, float, float, float]:
    """Sample (e1, e2, t1, t2) for anisotropic trace-1 2x2 positive definite pairs."""
    e1 = float(10.0 ** rng.uniform(-3.0, math.log10(0.45)))
    e2 = float(10.0 ** rng.uniform(-3.0, math.log10(0.45)))
    t1 = float(rng.uniform(0.0, math.pi))
    t2 = float(rng.uniform(0.0, math.pi))
    return e1, e2, t1, t2


def eval_probe_2_single_seed(seed: int, trials: int, check_null: bool = True) -> dict:
    require(trials >= 2, f"Probe 2 trials must be >= 2, got {trials}")
    rng = np.random.default_rng(seed + 1707)

    raw_gaps, coupled_gaps, duality_gaps = [], [], []
    err_drq_pinch, err_pooled_det, comm_norms = [], [], []

    max_null_duality = 0.0
    max_null_coupled = 0.0
    max_null_drq = 0.0
    max_null_raw_abs = 0.0

    for _ in range(trials):
        e1, e2, t1, t2 = sample_trace1_pd_params(rng)
        A1 = rot_pd_2x2(e1, t1)
        A2 = rot_pd_2x2(e2, t2)
        q = exact_n2_bethe_quantities(A1, A2)

        # Pooled basis S = (A1 + A2) / 2 (DRQ / Caelis diagonal-pinching baseline)
        S = 0.5 * (A1 + A2)
        _, V = np.linalg.eigh(S)
        A1_b = V.T @ A1 @ V
        A2_b = V.T @ A2 @ V
        A1_diag = np.diag(np.diag(A1_b))
        A2_diag = np.diag(np.diag(A2_b))

        D_exact = math.exp(q["log_D2"])
        D_pinch = mixed_disc_2x2(A1_diag, A2_diag)
        # Pooled Caelis 2! det(S) = 2 e_2(S)
        D_pooled = 2.0 * float(np.linalg.det(S))

        rel_drq = abs(D_exact - D_pinch) / max(D_exact, 1e-15)
        rel_pooled = abs(D_exact - D_pooled) / max(D_exact, 1e-15)
        cnorm = float(np.linalg.norm(A1 @ A2 - A2 @ A1, ord="fro"))

        raw_gaps.append(q["raw_uncoupled_gap"])
        coupled_gaps.append(q["coupled_bethe_gap"])
        duality_gaps.append(q["congruence_duality_gap"])
        err_drq_pinch.append(rel_drq)
        err_pooled_det.append(rel_pooled)
        comm_norms.append(cnorm)

        if check_null:
            # Sample-by-sample spectrum-matched commuting null: exact same (e1, e2), aligned angle t1
            A2_comm = rot_pd_2x2(e2, t1)
            qn = exact_n2_bethe_quantities(A1, A2_comm)
            Sn = 0.5 * (A1 + A2_comm)
            _, Vn = np.linalg.eigh(Sn)
            Dn_exact = math.exp(qn["log_D2"])
            Dn_pinch = mixed_disc_2x2(
                np.diag(np.diag(Vn.T @ A1 @ Vn)),
                np.diag(np.diag(Vn.T @ A2_comm @ Vn)),
            )
            max_null_duality = max(max_null_duality, abs(qn["congruence_duality_gap"]))
            max_null_coupled = max(max_null_coupled, abs(qn["coupled_bethe_gap"]))
            max_null_drq = max(max_null_drq, abs(Dn_exact - Dn_pinch) / max(Dn_exact, 1e-15))
            max_null_raw_abs = max(max_null_raw_abs, abs(qn["raw_uncoupled_gap"]))

    if check_null:
        require(max_null_duality < 1e-12, f"Commuting null Gamma - M nonzero: {max_null_duality}")
        require(max_null_drq < 1e-12, f"Commuting null DRQ pinch error nonzero: {max_null_drq}")

    x_raw = np.array(raw_gaps)
    x_coup = np.array(coupled_gaps)
    x_dual = np.array(duality_gaps)
    y_drq = np.array(err_drq_pinch)
    y_pool = np.array(err_pooled_det)
    y_comm = np.array(comm_norms)

    def stats_raw(x: np.ndarray) -> dict:
        r_drq = pearson_r(x, y_drq)
        rho_drq = spearman_rho(x, y_drq)
        r_pool = pearson_r(x, y_pool)
        r_comm = pearson_r(x, y_comm)
        return {
            "pearson_r_vs_drq_pinch_error": r_drq,
            "spearman_rho_vs_drq_pinch_error": rho_drq,
            "pearson_r_vs_pooled_det_error": r_pool,
            "pearson_r_vs_commutator_frob": r_comm,
            "clears_025_drq_gate": bool(r_drq >= 0.25),
            "clears_025_all_three": bool(r_drq >= 0.25 and r_pool >= 0.25 and r_comm >= 0.25),
        }

    s_raw = stats_raw(x_raw)
    s_coup = stats_raw(x_coup)
    s_dual = stats_raw(x_dual)

    out = {
        "raw_uncoupled_logD_minus_sum_beta": s_raw,
        "coupled_logD_minus_M": s_coup,
        "congruence_duality_Gamma_minus_M": s_dual,
    }
    if check_null:
        out["commuting_matched_null"] = {
            "sample_matched_eigenvalues": True,
            "max_abs_Gamma_minus_M": float(max_null_duality),
            "max_abs_coupled_gap": float(max_null_coupled),
            "max_rel_drq_pinch_error": float(max_null_drq),
            "max_abs_raw_uncoupled_gap": float(max_null_raw_abs),
        }
    return out


def _round_probe2_stats(stats: dict) -> dict:
    return {
        "pearson_r_vs_drq_pinch_error": round(float(stats["pearson_r_vs_drq_pinch_error"]), 4),
        "spearman_rho_vs_drq_pinch_error": round(float(stats["spearman_rho_vs_drq_pinch_error"]), 4),
        "pearson_r_vs_pooled_det_error": round(float(stats["pearson_r_vs_pooled_det_error"]), 4),
        "pearson_r_vs_commutator_frob": round(float(stats["pearson_r_vs_commutator_frob"]), 4),
        "clears_025_drq_gate": bool(stats["clears_025_drq_gate"]),
        "clears_025_all_three": bool(stats["clears_025_all_three"]),
    }


def run_probe_2(seed: int = 20261213, trials: int = 300, seed_sweep: int = 100) -> dict:
    require(seed_sweep >= 1, f"seed_sweep must be >= 1, got {seed_sweep}")
    primary = eval_probe_2_single_seed(seed, trials, check_null=True)

    # Deterministic multi-seed stability audit across consecutive seeds (unrounded aggregation)
    sweep_keys = (
        "raw_uncoupled_logD_minus_sum_beta",
        "coupled_logD_minus_M",
        "congruence_duality_Gamma_minus_M",
    )
    accum = {
        k: {"drq_pass": 0, "all3_pass": 0, "r_drq": [], "r_pool": [], "r_comm": []}
        for k in sweep_keys
    }
    for offset in range(seed_sweep):
        res = primary if offset == 0 else eval_probe_2_single_seed(seed + offset, trials, check_null=False)
        for k in sweep_keys:
            sk = res[k]
            accum[k]["drq_pass"] += int(sk["clears_025_drq_gate"])
            accum[k]["all3_pass"] += int(sk["clears_025_all_three"])
            accum[k]["r_drq"].append(float(sk["pearson_r_vs_drq_pinch_error"]))
            accum[k]["r_pool"].append(float(sk["pearson_r_vs_pooled_det_error"]))
            accum[k]["r_comm"].append(float(sk["pearson_r_vs_commutator_frob"]))

    def _enclosing_min_med_max(vals: list[float]) -> list[float]:
        v_min = float(np.min(vals))
        v_med = float(np.median(vals))
        v_max = float(np.max(vals))
        return [
            round(math.floor(v_min * 10000.0) / 10000.0, 4),
            round(v_med, 4),
            round(math.ceil(v_max * 10000.0) / 10000.0, 4),
        ]

    stability = {}
    for k in sweep_keys:
        a = accum[k]
        stability[k] = {
            "seeds_tested": seed_sweep,
            "pass_drq_gate_count": a["drq_pass"],
            "pass_all_three_count": a["all3_pass"],
            "r_drq_min_med_max": _enclosing_min_med_max(a["r_drq"]),
            "r_pool_min_med_max": _enclosing_min_med_max(a["r_pool"]),
        }

    s_raw = _round_probe2_stats(primary["raw_uncoupled_logD_minus_sum_beta"])
    s_coup = _round_probe2_stats(primary["coupled_logD_minus_M"])
    s_dual = _round_probe2_stats(primary["congruence_duality_Gamma_minus_M"])
    null_info = primary["commuting_matched_null"]

    def _classify(stats_obj: dict, null_max: float, stab_obj: dict) -> tuple[str, str, str]:
        null_clean = null_max < 1e-12
        primary_all3 = bool(stats_obj["clears_025_all_three"])
        sweep_all = int(stab_obj["pass_all_three_count"]) == seed_sweep
        sweep_any = int(stab_obj["pass_all_three_count"]) > 0

        if primary_all3 and null_clean:
            p_verdict = "VERIFIED"
        elif primary_all3:
            p_verdict = "PARTIAL_NONZERO_COMMUTING_NULL"
        else:
            p_verdict = "FALSIFIED"

        if sweep_all:
            sw_verdict = "VERIFIED"
        elif sweep_any:
            sw_verdict = "PARTIAL_UNSTABLE_SWEEP"
        else:
            sw_verdict = "FALSIFIED"

        if primary_all3 and sweep_all and null_clean:
            overall = "VERIFIED"
        elif primary_all3 or sweep_any:
            if not null_clean and not sweep_all:
                overall = "PARTIAL_NONZERO_COMMUTING_NULL_AND_UNSTABLE_SWEEP"
            elif not null_clean:
                overall = "PARTIAL_NONZERO_COMMUTING_NULL"
            else:
                overall = "PARTIAL_UNSTABLE_SWEEP"
        else:
            overall = "FALSIFIED"
        return p_verdict, sw_verdict, overall

    p_raw, sw_raw, v_raw = _classify(
        s_raw, float(null_info["max_abs_raw_uncoupled_gap"]), stability["raw_uncoupled_logD_minus_sum_beta"]
    )
    p_coup, sw_coup, v_coup = _classify(
        s_coup, float(null_info["max_abs_coupled_gap"]), stability["coupled_logD_minus_M"]
    )
    p_dual, sw_dual, v_dual = _classify(
        s_dual, float(null_info["max_abs_Gamma_minus_M"]), stability["congruence_duality_Gamma_minus_M"]
    )

    return {
        "gate_threshold_r": 0.25,
        "verdict_criteria": {
            "primary_seed_verified": "all three Pearson correlations >= 0.25 and commuting null < 1e-12",
            "sweep_verified": "100% of tested seeds clear all three Pearson correlations >= 0.25",
            "overall_verified": "both primary_seed_verified and sweep_verified hold",
        },
        "trials": trials,
        "raw_uncoupled_logD_minus_sum_beta": s_raw,
        "coupled_logD_minus_M": s_coup,
        "congruence_duality_Gamma_minus_M": s_dual,
        "commuting_matched_null": null_info,
        "multi_seed_stability": stability,
        "primary_verdict_raw_uncoupled": p_raw,
        "primary_verdict_coupled_logD_minus_M": p_coup,
        "primary_verdict_repaired_congruence_duality": p_dual,
        "sweep_verdict_raw_uncoupled": sw_raw,
        "sweep_verdict_coupled_logD_minus_M": sw_coup,
        "sweep_verdict_repaired_congruence_duality": sw_dual,
        "verdict_raw_uncoupled": v_raw,
        "verdict_coupled_logD_minus_M": v_coup,
        "verdict_repaired_congruence_duality": v_dual,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Stage-1 CPU empirical kill-gate probes")
    parser.add_argument("--seed", type=int, default=20261213, help="Deterministic PRNG seed")
    parser.add_argument("--trials-p1", type=int, default=100, help="Trials per regime in Probe 1 (>= 1)")
    parser.add_argument("--trials-p2", type=int, default=300, help="Trials in Probe 2 (>= 2)")
    parser.add_argument("--seed-sweep", type=int, default=100, help="Consecutive seeds for Probe 2 stability (>= 1)")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary")
    args = parser.parse_args()

    out = {
        "schema": "stage1_cpu_probes_v2",
        "seed": args.seed,
        "probe_1_hollow_involution_conditioning": run_probe_1(args.seed, args.trials_p1),
        "probe_2_mixed_discriminant_bethe_gap": run_probe_2(args.seed, args.trials_p2, args.seed_sweep),
    }

    if args.json:
        print(json.dumps(out, sort_keys=True, indent=2))
    else:
        p1 = out["probe_1_hollow_involution_conditioning"]
        p2 = out["probe_2_mixed_discriminant_bethe_gap"]
        print(
            f"PROBE1_HOLLOW_INVOLUTION verdict={p1['verdict']} "
            f"max_hollow={p1['max_hollow_residual']} max_refl_err={p1['max_spectral_reflection_residual']}"
        )
        print(
            "PROBE2_MIXED_DISC "
            f"raw_verdict={p2['verdict_raw_uncoupled']} (r_drq={p2['raw_uncoupled_logD_minus_sum_beta']['pearson_r_vs_drq_pinch_error']}) "
            f"coupled_verdict={p2['verdict_coupled_logD_minus_M']} (null_max={p2['commuting_matched_null']['max_abs_coupled_gap']}) "
            f"repaired_verdict={p2['verdict_repaired_congruence_duality']} "
            f"(r_drq={p2['congruence_duality_Gamma_minus_M']['pearson_r_vs_drq_pinch_error']}, "
            f"r_pool={p2['congruence_duality_Gamma_minus_M']['pearson_r_vs_pooled_det_error']}, "
            f"r_comm={p2['congruence_duality_Gamma_minus_M']['pearson_r_vs_commutator_frob']}, "
            f"null_max={p2['commuting_matched_null']['max_abs_Gamma_minus_M']})"
        )


if __name__ == "__main__":
    main()
