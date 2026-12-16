# Complex-Curl Schur–Cohn Collapse and Discrete Lyapunov Sylvester Inertia

Spectral stability in discrete time does not guarantee Euclidean energy decay. When an iteration $x_{k+1} = A x_k$ combines rotational coupling with nilpotent shear, its eigenvalues can sit well inside the unit disk while $\|A^k x_0\|_2^2$ spikes by orders of magnitude before collapsing; conversely, when $A$ is normal with pure skew-symmetric curl, the entire Schur–Cohn stability triangle collapses to a single rational disk inequality certified by the identity metric $P = I$. Separating those two regimes cleanly — and certifying stability right up to boundaries where IEEE 754 `binary64` rounds the margin to zero — requires exact cleared-denominator integer algebra rather than floating-point eigenvalue approximations.

## Algebraic Structure and Thresholds

### 1. Normal rotational curl ($2 \times 2$)

For the rotational curl operator
$$
A(a, b) = \begin{pmatrix} a & -b \\ b & a \end{pmatrix},
$$
normality holds identically: $A(a,b)^\top A(a,b) = A(a,b) A(a,b)^\top = (a^2 + b^2) I_2$, with trace $t = 2a$ and determinant $d = a^2 + b^2$. Because $1 + t + d = (1 + a)^2 + b^2$ and $1 - t + d = (1 - a)^2 + b^2$, the second and third Schur–Cohn margins are strictly positive whenever $a^2 + b^2 < 1$ (since $(1 \pm a)^2 + b^2 = 0$ would force $a = \mp 1, b = 0$, giving $a^2 + b^2 = 1$). All three Schur–Cohn inequalities therefore reduce to the single condition $a^2 + b^2 < 1$, which is simultaneously the Sylvester positive-definiteness condition for the identity Lyapunov residual
$$
Q_I = I_2 - A(a,b)^\top A(a,b) = (1 - a^2 - b^2) I_2.
$$
The certificate exercises four exact rational regimes over 10-step trajectories from $v_0 = (1, 0)^\top$:

| Case | $(a, b)$ | $r^2 = a^2 + b^2$ | $(m_1, m_2, m_3)$ | $(\Delta_1, \Delta_2)$ of $I - A^\top A$ | Final $\|x_{10}\|_2^2$ |
| --- | --- | --- | --- | --- | --- |
| `curl_stable` | $(3/5, 3/5)$ | $18/25$ | $(7/25, 73/25, 13/25)$ | $(7/25, 49/625)$ | $3570467226624 / 95367431640625$ |
| `curl_boundary` | $(3/5, 4/5)$ | $1$ | $(0, 16/5, 4/5)$ | $(0, 0)$ | $1$ |
| `curl_unstable` | $(3/5, 9/10)$ | $117/100$ | $(-17/100, 337/100, 97/100)$ | $(-17/100, 289/10000)$ | $480682838924478847449 / 10^{20}$ |
| `curl_neg_trace_stable` | $(-3/5, 2/5)$ | $13/25$ | $(12/25, 8/25, 68/25)$ | $(12/25, 144/625)$ | $137858491849 / 95367431640625$ |

### 2. Non-normal shear and sharp Lyapunov rescaling ($2 \times 2$)

Replacing the skew off-diagonal with a nilpotent shear yields
$$
A_s = \begin{pmatrix} 1/2 & s \\ 0 & 1/2 \end{pmatrix},
$$
whose characteristic polynomial $(z - 1/2)^2$ has Schur–Cohn margins $(3/4, 9/4, 1/4)$ independent of $s$. Despite spectral radius $1/2$, the identity metric fails as soon as $4 s^2 \ge 9/4$: for $P = \operatorname{diag}(1, M)$ with residual $Q(M) = P - A_s^\top P A_s$,
$$
Q(M) = \begin{pmatrix} 3/4 & -s/2 \\ -s/2 & 3M/4 - s^2 \end{pmatrix}, \qquad \Delta_1 = \frac{3}{4}, \qquad \Delta_2(M) = \frac{9M - 16 s^2}{16}.
$$
Thus $Q(M)$ is strictly positive definite if and only if $M > 16 s^2 / 9$ (and in general for $\operatorname{diag}(\alpha/q, \alpha/q)$ with shear $s/q$, $M > q^2 s^2 / (q^2 - \alpha^2)^2$). At $s = 16$:

- **Critical threshold:** $M_{\mathrm{crit}} = 4096/9 \approx 455.111$.
- **Identity metric ($M = 1$):** $\Delta_1 = 3/4$, $\Delta_2 = -4087/16 < 0$ (indefinite Sylvester inertia).
- **Sub-threshold witness ($M = 455$):** $\Delta_2 = -1/16 < 0$, witnessed explicitly by $v = (32, 3)^\top$ with $v^\top Q(455) v = -3/4 < 0$.
- **Exact boundary ($M = 4096/9$):** $\Delta_2 = 0$ (singular residual).
- **Certified metric ($M = 456$):** $\Delta_1 = 3/4 > 0$, $\Delta_2 = 1/2 > 0$. Along the 14-step trajectory from $x_0 = (0, 1)^\top$, the Euclidean norm squared spikes from $1$ to $1025/4 = 256.25$ at $k = 1$ before collapsing to $200705 / 268435456 \approx 7.48 \times 10^{-4}$ at $k = 14$, while the $P$-energy $x_k^\top P x_k$ decreases strictly at every step from $456$ to $25145 / 33554432$.

### 3. Coupled $3 \times 3$ curl-shear inertia and the `binary64` boundary trap

Coupling a contractive $2 \times 2$ rotational curl block to a damped third mode through a shear column $(c_1, c_2)^\top$,
$$
A = \frac{1}{q} \begin{pmatrix} a & -b & c_1 \\ b & a & c_2 \\ 0 & 0 & r \end{pmatrix},
$$
leaves the eigenvalues at $(a \pm ib)/q$ and $r/q$, so spectral stability holds whenever $a^2 + b^2 < q^2$ and $r^2 < q^2$. Under $P = \operatorname{diag}(1, 1, M)$, the leading minors of $Q = P - A^\top P A$ satisfy $\Delta_1 = (q^2 - a^2 - b^2)/q^2$, $\Delta_2 = \Delta_1^2$, and
$$
q^6 \Delta_3 = (q^2 - a^2 - b^2) \Big( M (q^2 - a^2 - b^2)(q^2 - r^2) - q^2 (c_1^2 + c_2^2) \Big).
$$
Positive definiteness therefore occurs if and only if
$$
M > M_{\mathrm{crit}} = \frac{q^2 (c_1^2 + c_2^2)}{(q^2 - a^2 - b^2)(q^2 - r^2)}.
$$
For $(q, a, b, c_1, c_2, r) = (5, 3, 3, 10, 5, 2)$, $M_{\mathrm{crit}} = 3125/147 \approx 21.2585$. Both $M = 1$ ($\Delta_3 = -20846/15625$) and $M = 21$ ($\Delta_3 = -266/15625$) fail the third Sylvester minor despite $\Delta_1, \Delta_2 > 0$, whereas $M = 22$ yields $(\Delta_1, \Delta_2, \Delta_3) = (7/25, 49/625, 763/15625)$. Starting from $(0, 0, 1)^\top$, the Euclidean norm squared spikes to $4266/625 = 6.8256$ at $k = 2$ and falls to $44630854488576 / 95367431640625 \approx 0.4680$ at $k = 10$, while the $P$-energy decays monotonically from $22$ at every step.

To demonstrate why floating-point boundary checks are unsound, the certificate pairs this with the $2 \times 2$ companion matrix
$$
A_{54} = \begin{pmatrix} 0 & -1 \\ (2^{54} - 1)/2^{54} & 0 \end{pmatrix}.
$$
Its exact Schur–Cohn margins are $(2^{-54}, 2 - 2^{-54}, 2 - 2^{-54})$, proving strict stability; in IEEE 754 `binary64` (evaluated through `volatile double` in C11 so `-O3` cannot fold it), `1.0 - ((double)(2^54 - 1) / (double)(2^54))` rounds to `0.0`, misclassifying a strictly stable operator as marginally unstable.

## Independent Three-Stack Verification

Three zero-shared-code artifacts verify the same mathematical claims from distinct foundations:

1. **Pure-`Init` Lean 4 (`lean/CurlSchur/Basic.lean`, toolchain `leanprover/lean4:v4.36.0`):**
   - Zero Mathlib, zero external packages, zero `sorry`, zero `axiom`, zero `native_decide`, zero `Classical.choice`.
   - Uses an axiom-free nested-structural Horner polynomial normaliser (`HPoly`) combined with explicit Schur-complement and sum-of-squares factorisations to prove **65 universally quantified domain theorems over `Int`** covering $2 \times 2$ and $3 \times 3$ Sylvester positive-definiteness and indefiniteness witnesses, rotational curl normality and energy trichotomy, cleared-denominator Schur–Cohn root localization (real rational and complex), exact non-normal shear Lyapunov thresholds (general and $1/2$ diagonal) with sharpness and transient spikes, and the $3 \times 3$ coupled curl-shear Sylvester threshold.
   - Every one of the 65 domain theorems prints `does not depend on any axioms` (`[]`) via `#print axioms`.
   - Passes `lake build` with 0 warnings and passes `leanchecker --fresh CurlSchur.Basic` with exit code `0` (direct `leanchecker` peak RSS is ~466 MiB, of which ~460 MiB is Lean 4.36.0's `Init` prelude and ~6 MiB is `CurlSchur.Basic`; `--fresh` peak RSS is ~509 MiB).
   - **Evidence label: `uncompiled_source` in this repository.** No CI job builds the Lean project, so the `lake build`, axiom-audit and `leanchecker` results above are not reproduced by a check here. The `84/84` mutant, three-mode parity and sanitizer counts below are author-reported until a check runs them.

2. **Exact Python Verifier (`python/verify_curl_schur.py`):**
   - Pure standard library (`fractions.Fraction`, `hashlib`, `json`, `re`), zero bare `assert` statements, strict canonical lowest-terms rational parsing.
   - Emits and independently verifies deterministic `certificate.json` (`PAYLOAD_SHA256=e73426ee740ab069688859550ce0282ed53f97bbf80e1dffc1fc613d24ce565d`, file SHA-256 `7fe626e5138f45be178a0a02359d01c98489fcd1f87885f15354697963674140`), replaying **84 forged mutants across 6 tamper classes** (14 per class: `schur_margin_violation`, `sylvester2_minor_violation`, `sylvester3_minor_violation`, `lyapunov_matrix_mismatch`, `trajectory_energy_tamper`, `encoding_hash_and_boundary_tamper`) with `84/84` killed and `0` false accepts.
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

3. **Independent Strict C11 Verifier (`src/curl_schur_cert.c`):**
   - Zero external libraries: includes a strict recursive-descent JSON reader, FIPS 180-4 SHA-256 over canonical sorted-key JSON, overflow-checked `__int128` rational arithmetic with exact 256-bit comparison products, a `volatile double` `binary64` negative control, and independent recomputation of every matrix identity, Sylvester minor, trajectory step, and all 84 adversarial mutants directly from `certificate.json`.
   - Compiles cleanly with zero warnings under both `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` and `-std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic`, produces stdout byte-identical to Python, rejects forged minors even under a recomputed `payload_sha256`, and runs ~1,778 full certificate verifications per second under `-O3` (`--bench 2000`).

## Reproduction

Run the full Lean, Python, and C11 verification pipeline from this directory:

```bash
./check.sh
```

Individual components can also be run directly:

```bash
# Lean 4 build + independent kernel check
(cd lean && lake build && lake env leanchecker --fresh CurlSchur.Basic)

# Exact Python verifier (all three modes)
python3 -I -B python/verify_curl_schur.py --verify certificate.json
python3 -I -O -B python/verify_curl_schur.py --verify certificate.json
python3 -I -B -W error python/verify_curl_schur.py --verify certificate.json

# Independent strict C11 verifier (-O3 and ASan/UBSan)
gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic src/curl_schur_cert.c -o /tmp/curl_schur_cert_o3
/tmp/curl_schur_cert_o3 certificate.json
/tmp/curl_schur_cert_o3 --bench 2000 certificate.json
gcc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic src/curl_schur_cert.c -o /tmp/curl_schur_cert_asan
/tmp/curl_schur_cert_asan certificate.json
```
