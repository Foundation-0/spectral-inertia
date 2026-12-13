#!/usr/bin/env python3
"""Genuine single-site source mutation suite for verify_hollow_mixed_disc.py.

Mutates one exact mathematical constant, sign, matrix entry, or output field at
a time in a temporary copy of python/verify_hollow_mixed_disc.py and confirms
that running the mutated verifier in isolated mode (`python3 -I -B`) fails with
the expected invariant-specific `ValueError: Verification failed:` diagnostic
for 100% of mutants (preventing syntax errors or unrelated exceptions from
inflating the kill score).
"""

from pathlib import Path
import subprocess
import sys
import tempfile


# Each tuple: (name, exact_single_site_target, replacement, expected_diagnostic_substring)
MUTATIONS = [
    ("S01_ico_col_norm", "col_norm = (20, 4)", "col_norm = (21, 4)", "V_ico^T V_ico mismatch"),
    ("S02_ico_row_norm", "row_norm = (10, 2)", "row_norm = (11, 2)", "V_ico row norm mismatch"),
    ("S03_ico_conference_sq", "require(C_sq[i][j] == (5 if i == j else 0)", "require(C_sq[i][j] == (6 if i == j else 0)", "C_ico^2 != 5 I"),
    ("S04_ico_comp_det_sign", "require(detS == -detSc", "require(detS == detSc", "Complementary triple det not negated"),
    ("S05_ico_charpoly_factor", "expected_cp = (t - 2) * (t + 1) * (t + 1)", "expected_cp = (t - 2) * (t - 1) * (t + 1)", "Icosahedral charpoly mismatch"),
    ("S06_zalpha_minpoly", "minpoly_const = 4 if fault == \"M05_zalpha_minpoly_const\" else 5", "minpoly_const = 4 if fault == \"M05_zalpha_minpoly_const\" else 4", "ZAlpha minpoly failed"),
    ("S07_sqrt5_upper_bracket", "s5_hi = 223606797 if fault == \"M03_sqrt5_upper_tighten\" else 223606798", "s5_hi = 223606797 if fault == \"M03_sqrt5_upper_tighten\" else 223606797", "sqrt(5) bracket failed"),
    ("S08_sin_pi5_lower_bracket", "a_lo = 58778526 if fault == \"M04_sin_pi5_lower_tighten\" else 58778525", "a_lo = 58778526 if fault == \"M04_sin_pi5_lower_tighten\" else 58778526", "sin(pi/5) lower bracket failed"),
    ("S09_paired_4x4_det_sign", "cross_sign = 2 if fault == \"M16_paired_4x4_det_sign\" else -2", "cross_sign = 2 if fault == \"M16_paired_4x4_det_sign\" else 2", "4x4 paired hollow block determinant identity failed"),
    ("S10_fwht8_involution_sq", "require(K8_sq[i][j] == (4 if i == j else 0)", "require(K8_sq[i][j] == (5 if i == j else 0)", "K8^2 != 4 I_8"),
    ("S11_fwht8_null_eigval", "require(kv == [-fwht8_scale * x for x in v_null]", "require(kv == [fwht8_scale * x for x in v_null]", "FWHT contiguous block null eigenvector check failed"),
    ("S12_pyth4_involution_entry", "[0, 3, 4, 0],\n        [3, 0, 0, -4],", "[0, 2, 4, 0],\n        [2, 0, 0, -4],", "K4^2 != 25 I_4"),
    ("S13_n2_projector_R4", "R4 = [[(3, 0), (0, 1)], [(0, 1), (1, 0)]]", "R4 = [[(3, 0), (0, 2)], [(0, 2), (1, 0)]]", "R4^2 != 4 R4"),
    ("S14_n2_headline_numerator", "expected_num = 67072 if fault == \"M08_n2_headline_numerator\" else 67073", "expected_num = 67072 if fault == \"M08_n2_headline_numerator\" else 67072", "k=8 D2 != 67073/262144"),
    ("S15_gl2_congruence_scale", "expected_gl2_scale = 8 if fault == \"M10_gl2_congruence_factor\" else gl2_det_sq", "expected_gl2_scale = 8 if fault == \"M10_gl2_congruence_factor\" else 8", "GL_2 congruence covariance failed"),
    ("S16_householder_trace_sum", "    B1 = [[10, -2, -2], [-2, 4, 4], [-2, 4, 4]]\n    B2 =", "    B1 = [[11, -2, -2], [-2, 4, 4], [-2, 4, 4]]\n    B2 =", "tr(B1) != 18"),
    ("S17_variance_identity_rhs", "expected_var_rhs = 3 if fault == \"M13_variance_identity_rhs\" else 2", "expected_var_rhs = 3 if fault == \"M13_variance_identity_rhs\" else 3", "Variance identity V + sum Var != 2"),
    ("S18_gl3_congruence_scale", "expected_gl3_scale = det_t3 if fault == \"M14_gl3_congruence_factor\" else gl3_det_sq", "expected_gl3_scale = det_t3 if fault == \"M14_gl3_congruence_factor\" else det_t3", "GL_3 congruence scaling failed"),
    ("S19_pooled_caelis_det", "pooled_caelis_q = Fraction(6 * pooled_det_bsum, (3 * denom) ** 3)", "pooled_caelis_q = Fraction(5 * pooled_det_bsum, (3 * denom) ** 3)", "Pooled 6*det((A1+A2+A3)/3) != 2/9"),
    ("S20_output_field_tamper", "\"paired_4x4_block_det\": det_b4,", "\"paired_4x4_block_det\": det_b4 + 1,", "Certificate mismatch against"),
]


def matches_final_diagnostic(stderr: str, expected_diag: str) -> tuple[bool, str]:
    """Validate strictly against the final non-empty exception line in stderr
    (ignoring source code lines quoted in the traceback)."""
    lines = [ln.strip() for ln in stderr.splitlines() if ln.strip()]
    if not lines:
        return False, ""
    final_line = lines[-1]
    ok = final_line.startswith("ValueError: Verification failed:") and (expected_diag in final_line)
    return ok, final_line


def verify_negative_control(source: str, cert_path: Path, tmp: Path) -> None:
    """Negative control: ensure an unrelated ValueError raised at a real mutation
    site (whose traceback still quotes the original require(...) message) is
    REJECTED by matches_final_diagnostic."""
    target = 'require(C_sq[i][j] == (5 if i == j else 0), f"C_ico^2 != 5 I at ({i},{j})")'
    if source.count(target) != 1:
        raise RuntimeError("Negative control target mismatch")
    # Inject a deliberate unrelated diagnostic right on the failing check line
    replacement = (
        'require(C_sq[i][j] == (6 if i == j else 0), "unrelated diagnostic")  # C_ico^2 != 5 I'
    )
    neg_file = tmp / "NEG_CTRL_wrong_diag.py"
    neg_file.write_text(source.replace(target, replacement, 1), encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(neg_file), "--verify", str(cert_path)],
        capture_output=True,
        text=True,
    )
    if proc.returncode == 0:
        raise RuntimeError("Negative control unexpectedly exited 0")
    # Confirm the expected substring DOES appear in the traceback body (making the test nontrivial)
    if "C_ico^2 != 5 I" not in proc.stderr:
        raise RuntimeError("Negative control traceback did not quote expected source text")
    matched, final_line = matches_final_diagnostic(proc.stderr, "C_ico^2 != 5 I")
    if matched:
        raise RuntimeError(f"Negative control falsely accepted unrelated diagnostic: {final_line!r}")


def main():
    study_dir = Path(__file__).resolve().parent.parent
    src_path = study_dir / "python" / "verify_hollow_mixed_disc.py"
    cert_path = study_dir / "certificate.json"
    source = src_path.read_text(encoding="utf-8")

    killed = 0
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        verify_negative_control(source, cert_path, tmp)
        for name, target, replacement, expected_diag in MUTATIONS:
            count = source.count(target)
            if count != 1:
                raise RuntimeError(f"Mutation {name}: expected 1 match for target, found {count}")
            mutated = source.replace(target, replacement, 1)
            mut_file = tmp / f"{name}.py"
            mut_file.write_text(mutated, encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, "-I", "-B", str(mut_file), "--verify", str(cert_path)],
                capture_output=True,
                text=True,
            )
            if proc.returncode == 0:
                raise RuntimeError(f"SURVIVING SOURCE MUTANT: {name}")
            matched, final_line = matches_final_diagnostic(proc.stderr, expected_diag)
            if not matched:
                raise RuntimeError(
                    f"Mutation {name}: unexpected final exception line (rc={proc.returncode}), "
                    f"expected substring {expected_diag!r}, final_line={final_line!r}"
                )
            killed += 1

    print(f"SINGLE_SITE_SOURCE_MUTANTS_PASS {killed}/{len(MUTATIONS)} killed (0 survivors, negative control PASS)")


if __name__ == "__main__":
    main()
