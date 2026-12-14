# Hollow-Involution Complementarity & Non-Commuting Mixed-Discriminant Certification

Selecting a well-conditioned $r \times r$ submatrix from a $2r \times r$ equal-norm tight frame and bounding the mixed discriminant of $n$ non-commuting positive semidefinite matrices share the same failure mode: diagonal or block-local surrogates collapse when off-diagonal coupling carries the spectrum. For any equal-norm tight frame $U \in \mathbb{R}^{2r \times r}$ ($U^\top U = I_r$, $\|u_i\|_2^2 = 1/2$), the matrix $M = 2 U U^\top - I_{2r}$ is a symmetric hollow involution ($M^\top = M$, $M^2 = I_{2r}$, $\operatorname{diag}(M) = 0$) whose complementary $r \times r$ principal blocks $A = M[S, S]$ and $D = M[S^c, S^c]$ satisfy exact spectral reflection, $\operatorname{spec}(D) = -\operatorname{spec}(A)$, forcing $\sigma_{\min}^2(U_S)$ and $\sigma_{\min}^2(U_{S^c})$ to separate strictly if and only if $\lambda_{\min}(A) + \lambda_{\max}(A) \neq 0$ (which for hollow $3 \times 3$ blocks is equivalent to $\det(A) \neq 0$). In parallel, for positive definite tuples $A = (A_1, \dots, A_n)$, the mixed discriminant $D(A)$ obeys congruence scaling $D(T A_1 T^\top, \dots, T A_n T^\top) = (\det T)^2 D(A)$ and reduces to the permanent on diagonal inputs and to $(n - p)!\,p!\,e_p(S)$ under identity polarisation $D_n(I, \dots, I, S, \dots, S)$. Yet non-commuting inputs $[A_i, A_j] \neq 0$ can break diagonal pinching and defeat any dimension-dependent upper approximation factor on $D(A)$ in terms of the coupled Bethe lower estimate $e^{M(A)} \le D(A)$ — the lower estimate remains valid while the ratio $D(A)e^{-M(A)}$ diverges without bound already at $n = 2$ — whereas restoring congruence optimisation $\Gamma(A) = \min_{S \succ 0,\,\det S = 1} \sum_i \beta(S A_i S) = \max_{S \succ 0,\,\det S = 1} M(S A S)$ recovers a dimension-dependent two-sided guarantee ($e^{\Gamma(A)} \le D(A) \le c_n e^{\Gamma(A)}$, with $c_2 = 2$).

This study builds an independent multi-oracle certification suite around the theorems and constructions from [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) (`#1586`, `#1702`, `#1707`) together with locally certified concrete algebraic specialisations (detailed in [`STUDY.md`](STUDY.md)), and tests two deterministic CPU empirical kill-gate probes against matched nulls:

1. **Exact-$\mathbb{Q}$ Python verifier** ([`python/verify_hollow_mixed_disc.py`](python/verify_hollow_mixed_disc.py)) — standard library only (`int`, `fractions.Fraction`), zero floats in any proof path, zero bare `assert` statements, zero hardcoded mathematical outputs, mutually exclusive CLI verification modes, byte-identical canonical JSON across `-I -B`, `-I -O -B`, and `-I -B -W error`, plus 16 live-path inline adversarial mutants (`16/16` killed) and 20 single-site source mutations ([`python/run_mutation_suite.py`](python/run_mutation_suite.py), `20/20` killed with final-line invariant-specific diagnostic substring matches prefixed by `ValueError: Verification failed:` and a negative control).
2. **Strict ISO C11 verifier** ([`src/hollow_mixed_disc_cert.c`](src/hollow_mixed_disc_cert.c)) — pure 64-bit signed integer arithmetic (`int64_t`, zero non-standard 128-bit extensions, checked `strtol` and checked stream emission), compiles cleanly under `-std=c11 -Wall -Wextra -Werror -pedantic` (`-O3` and `-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`), and emits byte-identical JSON to Python (`SHA-256: c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370`).
3. **Pure-`Init` Lean 4.36.0 formalisation** ([`lean/HollowMixedDisc/Basic.lean`](lean/HollowMixedDisc/Basic.lean)) — `152` public theorems (plus `2` audited private helper theorems) covering the universal ring, block, reflection, congruence, polarisation, and cleared-denominator blowup identities alongside concrete representative witnesses (exact artifact-by-artifact coverage matrix in [`STUDY.md`](STUDY.md)), zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`Classical`, with all `152/152` public theorems verified (`[]` axioms, matched one-to-one against Lean's elaborated environment) by [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) and both `2/2` private helper theorems independently verified (`[]` axioms) by the elaborated-environment `collectAxioms` query in [`check.sh`](check.sh), plus full kernel replay via `leanchecker --fresh` (`RC=0`).
4. **Stage-1 CPU empirical probes** ([`python/stage1_cpu_probes.py`](python/stage1_cpu_probes.py)) — deterministic NumPy probes testing hollow-involution conditioning lift on equal-norm tight frames (`VERIFIED` on the `>= 5%` mean-lift gate across all 7 regimes using Gram eigendecompositions, exact integer partition costs on `FWHT`, and deterministic `1e-12` tie-preference toward $S$, with both the exact dyadic half-split symmetry obstruction and the discrete-rank bimodal caveat at `FWHT` $r \ge 8$ documented explicitly) and mixed-discriminant Bethe gap correlation (`FALSIFIED` for raw uncoupled $\log D_2 - \sum \beta$; `PARTIAL` for coupled $\log D_2 - M$, which retains a nonzero commuting null up to $\log 2$ and passes `73/100` seeds across all three metrics; `VERIFIED` for congruence duality $\Gamma - M$ across `100/100` seeds with commuting null $\approx 4.44 \times 10^{-15}$, $\le 4.45 \times 10^{-15}$).

## Layout

| Path | Purpose |
| --- | --- |
| [`STUDY.md`](STUDY.md) | Mathematical formulation, attribution, artifact coverage matrix, certified witnesses, Stage-1 probes, and scope boundary |
| [`certificate.json`](certificate.json) | Canonical deterministic certificate (`SHA-256: c5b19feb421b277e2249cdf7ee29e2e060d0f9f74ffd967da748b8633b599370`) |
| [`python/verify_hollow_mixed_disc.py`](python/verify_hollow_mixed_disc.py) | Exact-$\mathbb{Q}$ witness verifier and 16-mutant live-path inline suite |
| [`python/run_mutation_suite.py`](python/run_mutation_suite.py) | 20-mutant genuine single-site source mutation harness (`20/20` killed) |
| [`python/stage1_cpu_probes.py`](python/stage1_cpu_probes.py) | Deterministic Stage-1 CPU kill-gate probes (requires NumPy) |
| [`src/hollow_mixed_disc_cert.c`](src/hollow_mixed_disc_cert.c) | Independent strict ISO C11 64-bit replay and benchmark |
| [`lean/HollowMixedDisc/Basic.lean`](lean/HollowMixedDisc/Basic.lean) | Pure-`Init` Lean 4.36.0 proofs (`152` public theorems, zero axioms) |
| [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) | Axiom audit driver (`#print axioms` on every public theorem) |
| [`check.sh`](check.sh) | Fail-closed end-to-end verification script (`--allow-partial` optional when Lean tools are absent) |

## Reproduction

```bash
cd studies/hollow-involution-mixed-discriminant
./check.sh
```

To run the optional deterministic Stage-1 CPU empirical probes (requires NumPy):

```bash
CUDA_VISIBLE_DEVICES="" python3 -I -B python/stage1_cpu_probes.py --json
```

See [`STUDY.md`](STUDY.md) for the exact algebraic identities, artifact-by-artifact coverage table, empirical probe breakdowns, and attribution.
