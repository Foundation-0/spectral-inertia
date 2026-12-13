# Krawczyk–Sylvester–Morse Exact Certification Study

Grid-sampled spectral diagnostics and floating-point root finders fail silently at the exact boundary where topology changes. A point-sampled Hessian can report uniform positive definiteness on every vertex of a fine mesh while hiding an interior saddle inside a single cell; an IEEE-754 `binary64` determinant can suffer catastrophic cancellation on a harmonic $3 \times 3$ Hessian and flip its inferred Morse index from $1$ to $2$, breaking the global Poincaré–Hopf balance by $\pm 2$; and a leading principal minor $\Delta_1(B)$ containing zero stalls naive unpivoted Sylvester tests even when the full matrix is uniformly invertible on $B$.

This study couples three exact integer-interval operators into one verifiable chain:

1. **Krawczyk contraction over dyadic boxes:** Given a box $B = c + [-r, r]^3$, a midpoint preconditioner $Y \approx H(c)^{-1}$, a gradient enclosure $g(c) \in [g_{\mathrm{lo}}, g_{\mathrm{hi}}]$, and a symmetric Hessian enclosure $H(B) \subseteq [H_{\mathrm{lo}}, H_{\mathrm{hi}}]$, the scaled contraction factor
   $$\rho = \left\| I - Y\,H(B) \right\|_\infty < 1$$
   together with strict componentwise inclusion
   $$|Y\,g(c)|_i + \rho\,r_i < r_i \qquad (i \in \{1,2,3\})$$
   ensures that the Krawczyk operator maps $B$ strictly into its interior and is a strict $\ell_\infty$ contraction on $B$. Pairwise coordinate separation of boxes certifies distinctness.
2. **Permutation-pivoted interval Sylvester inertia + harmonic exclusion:** For a real symmetric $3 \times 3$ matrix $H$ with entries $(a,b,c; b,e,f; c,f,i)$ and leading principal minors $\Delta_1 = a$, $\Delta_2 = ae - b^2$, and $\Delta_3 = \det(H)$, the exact algebraic identity
   $$a\,\Delta_3 = \Delta_2 (ai - c^2) - (af - bc)^2$$
   fixes the signature whenever $0 \notin \Delta_1(B)$, $0 \notin \Delta_2(B)$, and $0 \notin \Delta_3(B)$ (allowing symmetric coordinate permutations $P H P^\top$ whenever the unpivoted $\Delta_1$ crosses zero). When $H$ is harmonic ($\operatorname{tr} H = a + e + i = 0$) and non-degenerate ($\Delta_3 \neq 0$), Earnshaw's exclusion holds purely algebraically over any ordered ring: neither $(3,0,0)$ nor $(0,0,3)$ is possible, so $\operatorname{sgn}(\Delta_3)$ alone locks the Morse index $\mu(H) \in \{1, 2\}$ ($\mu = 1$ for $\Delta_3 > 0$, $\mu = 2$ for $\Delta_3 < 0$). Negating the Hessian swaps positive and negative counts ($\mu(-H) = 3 - \mu(H)$), relating the potential $V$ to the electric field $E = -\nabla V$.
3. **Morse parity and fold-pair invariance:** Over isolated non-degenerate equilibria $\{x_1, \dots, x_m\}$, the signed parity sum
   $$\chi = \sum_{k=1}^{m} (-1)^{\mu(x_k)}$$
   is invariant under inserting or removing a non-degenerate fold pair of adjacent indices $(k, k+1)$ because $(-1)^k + (-1)^{k+1} = 0$, while a single index corruption of parity shifts $\chi$ by $\pm 2$.

---

## Certified Benchmarks and Adversarial Witnesses

All seven blocks below are deterministically verified and serialised into [`certificate.json`](certificate.json) (`SHA-256: 97d3a46fb07deaf04d6f35bf328bb85af32c4025e2c5079f1fa243fbc57cdde7`), with exact byte-for-byte agreement between Python (`-I -B`, `-I -O -B`, `-I -B -W error`) and strict ISO C11 (`-O3` and `-O1 -fsanitize=address,undefined`).

### 1. Maxwell $n = 4$ Coulomb Configuration (11 Equilibria)

Four positive point charges in $\mathbb{R}^3$ produce 11 isolated, non-degenerate equilibria in the shared enclosure file [`witness_int128.txt`](witness_int128.txt), independently derived from exact rational arithmetic and replayed in scaled integers by Python, C11, and the Lean kernel:

- **Pairwise disjointness:** all $\binom{11}{2} = 55$ box pairs are strictly separated on at least one coordinate axis.
- **Krawczyk contraction:** all $11/11$ boxes pass strict interior inclusion and contraction, with worst-case contraction factor
  $$\rho_{\max} = \frac{60{,}695{,}809{,}327{,}360}{1{,}152{,}921{,}504{,}606{,}846{,}976} \approx 5.2645 \times 10^{-5} \ll 1.$$
- **Harmonicity and non-degeneracy:** all $11/11$ boxes enclose $\operatorname{tr}(H) = 0$ (maximum trace interval width $1458 / 2^{30} \approx 1.358 \times 10^{-6}$) and exclude $\Delta_3 = 0$.
- **Morse index profile and Poincaré–Hopf balance:**
  - Potential $V$: indices `[2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2]`, counts `(m_0, m_1, m_2, m_3) = (0, 4, 7, 0)`, signed sum $+3$.
  - Electric field $E = -\nabla V$: complementary indices `[1, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1]`, counts `(0, 7, 4, 0)`, signed sum $-3 = 1 - 4$.

### 2. Polynomial Grid Blind Spot (1,331-Point $11^3$ Mesh)

For the 3D potential $V(x,y,z) = \frac{1}{2}x^2 + \frac{1}{2}y^2 + \frac{1}{12}(z - \frac{1}{20})^4 - \frac{3}{3200}z^2$, every point of the $11 \times 11 \times 11$ grid ($1{,}331$ vertices) has strictly positive-definite Hessian `(3, 0, 0)` with minimum scaled eigenvalue floor $1/1600 > 0$. At the interior point $(0, 0, 1/20)$, however, $\det H = -3/1600 < 0$ and the exact inertia flips to `(2, 0, 1)`. Evaluating the interval Hessian over the containing cell returns the scaled $H_{zz}$ enclosure $[-3, 1]$, immediately flagging the fold crossing without evaluating the interior point.

### 3. Electrostatic Coulomb Grid Blind Spot

On the real 4-charge Coulomb potential itself, an $11^3$ ($1{,}331$-point) dyadic grid enclosing equilibrium `#2` reports uniform potential inertia `(1, 0, 2)` at every single grid vertex (minimum scaled determinant $22{,}698{,}963{,}432{,}503{,}087{,}076$ at scale $2^{24}$), yet the certified interior equilibrium inside cell `[5, 5, 0]` has flipped inertia `(2, 0, 1)`. The interval Sylvester test on that cell refuses to certify constant inertia and flags the crossing.

### 4. Permutation-Pivoted Sylvester with $0 \in \Delta_1(B)$

For the scaled interval matrix $100\,H(B)$ with $H_{00} \in [-1, 1]$, $H_{01} = H_{10} = 100$, $H_{11} = 200$, $H_{22} = 300$, the leading minor $\Delta_1$ straddles zero so unpivoted Sylvester stalls. Applying the symmetric permutation $(2, 1, 0)$ yields strictly separated minors and certifies uniform inertia `(2, 0, 1)` with scaled determinant enclosure $[-3{,}060{,}000, -2{,}940{,}000]$.

### 5. Exact Harmonic `binary64` Cancellation Trap

With common denominator $D = 3{,}355{,}443{,}200$ and cleared integer entries
$$a = -324{,}259{,}173{,}170{,}676{,}029,\quad b = 432{,}345{,}564{,}227{,}568{,}072,\quad e = -576{,}460{,}752{,}303{,}424{,}071,\quad i = 900{,}719{,}925{,}474{,}100{,}100$$
(and $c = f = 0$), the matrix is strictly harmonic ($a + e + i = 0$), yet:
- Exact arithmetic gives $\Delta_2^{\mathrm{cleared}} = -22{,}517{,}998{,}136{,}852{,}503{,}125 < 0$ and $\Delta_3^{\mathrm{cleared}} = -20{,}282{,}409{,}603{,}651{,}711{,}519{,}293{,}851{,}041{,}812{,}812{,}500 < 0$, certifying exact field Morse index `1` (potential index `2`) and preserving global field parity `-3`.
- IEEE-754 `binary64` rounding of $ae - b^2$ flips the sign of $\Delta_2$ and $\Delta_3$ to positive, misclassifying the Morse index as `2` and corrupting global field parity from `-3` to `-1`.

### 6. 3D Fold-Pair Creation Witness

A non-degenerate 3D fold pair with branches of certified inertia `(1, 0, 2)` (index `1`) and `(2, 0, 1)` (index `2`) passes Krawczyk certification on both boxes with exact contraction factor $\rho = 16/64 = 1/4$ and contributes $(-1)^1 + (-1)^2 = 0$ to the Poincaré–Hopf sum.

### 7. Adversarial Mutation Suite

Seventy-six algorithmic mutants corrupting Krawczyk bounds, contraction factors, box disjointness, Hessian symmetry, Sylvester signs, harmonic traces, fold invariance, and the `binary64` trap are executed in both Python and C11. All **`76/76`** mutants are rejected (`0` false accepts).

---

## Performance and Formal Verification Summary

| Verification Pillar | Result | Notes |
| --- | --- | --- |
| Python 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS** | Bit-identical JSON (`SHA-256: 97d3a46f...cdde7`), `0` bare `assert`s |
| C11 `-O3` (`-std=c11 -pedantic -Wall -Wextra -Werror`) | **PASS** | `25.54M` wall checks/s (`25.89M` CPU checks/s) over `40M` centred-radius `__int128` checks (`checksum=e209a6e79c1f33dc`), byte-identical JSON |
| C11 `-O1 -fsanitize=address,undefined` | **PASS** | `6.64M` wall checks/s over `2M` checks (`checksum=59cf684c4648cbb0`), `0` ASan/UBSan diagnostics, byte-identical JSON |
| Adversarial mutation suite | **76 / 76 killed** | `0` survivors across both Python and C11 |
| Lean 4.36.0 `lake build` (`prelude` + `Init.Data.Int.Basic` + `Init.NotationExtra`) | **PASS** | `107 / 107` public theorems, `0` Mathlib, `0` `sorry`, `1.72 s` build (`278.87 MiB` peak RSS) |
| Lean `#print axioms` | **`[]` on all 107** | Zero `sorryAx`, zero `Classical.choice`, zero `propext`, zero `Quot.sound` |
| Independent kernel replay (`leanchecker --fresh KrawczykSylvesterMorseCert`) | **PASS** | `RC=0`, `1.80 s` wall time, **`178.20 MiB` peak RSS** |

---

## Scope and Trust Boundary

The Lean 4 module [`lean/KrawczykSylvesterMorseCert.lean`](lean/KrawczykSylvesterMorseCert.lean) proves the following directly inside the kernel with zero axioms:

- **Ordered-ring and interval arithmetic** (`ivl_add_mem`, `ivl_sub_mem`, `ivl_mul_corner_bounds`, `ivl_sq_bounds`, plus centred-radius soundness `centered_add_sound`, `centered_mul_sound`, `centered_sq_sound`, `centered_pos_sound`, `centered_neg_sound`, `centered_zero_in_trace` matching the C11 fast path).
- **Sylvester–Schur algebra and uniform inertia** (`det3_cofactor_eq`, `sylvester_schur_identity`, `det2_scale`, `det3_scale`, `det2_neg`, `det3_neg`, `sylvester3_index_uniform`, `sylvester3_negate_index_complement`).
- **Harmonic Earnshaw exclusion** (`harmonic2_det_nonpos`, `harmonic2_det_neg`, `harmonic3_no_all_pos`, `harmonic3_no_all_neg`, `harmonic3_index_determined_by_det3`).
- **Krawczyk contraction, uniqueness, and box separation** (`krawczyk_inclusion_implies_contraction`, `krawczyk_contraction_unique`, `boxes_disjoint_no_common_point`).
- **Morse parity and fold invariance** (`fold_pair_parity_zero`, `poincare_hopf_acc_append`, `poincare_hopf_acc_fold_invariant`, `poincare_hopf_fold_invariant`, `maxwell_n4_field_is_complement`, `maxwell_n4_potential_parity`, `maxwell_n4_field_parity`, `maxwell_n4_single_flip_corrupts_parity`).
- **Kernel replay of all concrete witnesses** (`maxwell_n4_55_pairs_disjoint`, `maxwell_n4_all_krawczyk_certified`, `maxwell_n4_all_harmonic_trace_zero`, `maxwell_n4_max_rho_exact`, `maxwell_n4_max_trace_width_exact`, `maxwell_n4_exact_sylvester_indices`, `polynomial_blind_spot_grid_11_slices_pos`, `polynomial_blind_spot_interior_and_cell`, `pivoted_zero_delta1_exact_interval`, `binary64_trap_harmonic`, `binary64_trap_exact_det2`, `binary64_trap_exact_det3`, `binary64_trap_exact_index_vs_float_flip`, `fold_pair_3d_exact_witness`).

Two classical analytic bridges sit outside the pure-`Init` Lean kernel and are treated as standard mathematical theorems rather than re-formalised here: (1) existence of a real fixed point in $B \subset \mathbb{R}^3$ from Banach's contraction mapping theorem and the mean-value enclosure $g(x) - g(c) \in H(B)(x - c)$, and (2) the topological identification of the global signed sum $\sum (-1)^{\mu(x_k)}$ with the Euler characteristic $1 - n$ of the punctured compactified 3-sphere $\mathbb{R}^3 \setminus \{x_1, \dots, x_n\}$ via the Poincaré–Hopf theorem (assuming all equilibria of $V$ have been exhausted globally). Within each certified box, the integer-interval arithmetic, algebraic inertia classification, contraction uniqueness, and parity identities are checked exhaustively without floating-point rounding or unverified axioms.
