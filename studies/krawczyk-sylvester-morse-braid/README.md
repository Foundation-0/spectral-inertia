# Krawczyk–Sylvester–Morse Exact Certifier

A single numerical Hessian checked on a finite grid cannot guarantee either that an equilibrium exists inside a box or that its Morse index stays constant across it, because a fold can pass invisibly between grid nodes and IEEE-754 cancellation can flip the sign of a small principal minor while leaving the trace looking clean. This study braids three exact operators over a shared integer-interval witness format (`witness_int128.txt`): a Krawczyk contraction box that isolates a unique equilibrium $x^*$ inside $B$, a permutation-pivoted interval Sylvester inertia test on the symmetric Hessian enclosure $H(B)$ that locks the Morse index $\mu(x^*)$ uniformly across the entire box, and a global Morse parity / Poincaré–Hopf signed sum that couples all isolated equilibria through $\sum_k (-1)^{\mu(x_k^*)}$.

Every result is replayed independently by three zero-shared-code artefacts:

1. **Exact-$\mathbb{Q}$ Python verifier** ([`python/verify_krawczyk_morse.py`](python/verify_krawczyk_morse.py)) — stdlib-only (`fractions.Fraction`, `math.isqrt`), zero floats in any proof path, zero bare `assert` statements, bit-identical canonical JSON across `-I -B`, `-I -O -B`, and `-I -B -W error`, plus a 76-mutant adversarial falsification suite (`76/76` killed, `0` survivors).
2. **Strict ISO C11 verifier** ([`src/krawczyk_sylvester_morse.c`](src/krawczyk_sylvester_morse.c)) — compiles cleanly under `-std=c11 -pedantic -Wall -Wextra -Werror` (`-O3` and `-O1 -fsanitize=address,undefined`), produces byte-identical JSON to Python (`SHA-256: 97d3a46fb07deaf04d6f35bf328bb85af32c4025e2c5079f1fa243fbc57cdde7`), and runs a centred-radius exact `__int128` interval kernel at `> 25M` box certifications per second under `-O3`.
3. **Pure-`Init` Lean 4.36.0 formalisation** ([`lean/KrawczykSylvesterMorseCert.lean`](lean/KrawczykSylvesterMorseCert.lean)) — built directly on `prelude`, `Init.Data.Int.Basic`, and `Init.NotationExtra` with zero Mathlib dependencies and **zero axioms (`[]`)** across all 107 public theorems, replayed from scratch by `leanchecker --fresh` in `~1.8 s` at `< 180 MiB` peak RSS.

## Layout

| Path | Purpose |
| --- | --- |
| [`STUDY.md`](STUDY.md) | Mathematical formulation, scope boundaries, certified witnesses, and adversarial controls |
| [`witness_int128.txt`](witness_int128.txt) | Shared deterministic scaled-integer enclosures for the 11-equilibrium Maxwell $n = 4$ Coulomb configuration |
| [`certificate.json`](certificate.json) | Canonical deterministic certificate (`SHA-256: 97d3a46fb07deaf04d6f35bf328bb85af32c4025e2c5079f1fa243fbc57cdde7`) |
| [`python/verify_krawczyk_morse.py`](python/verify_krawczyk_morse.py) | Exact-$\mathbb{Q}$ witness derivation, interval Sylvester/Krawczyk/Morse replay, and 76-mutant suite |
| [`src/krawczyk_sylvester_morse.c`](src/krawczyk_sylvester_morse.c) | Independent C11 replay and centred-radius `__int128` throughput benchmark |
| [`lean/KrawczykSylvesterMorseCert.lean`](lean/KrawczykSylvesterMorseCert.lean) | Pure-`Init` Lean 4.36.0 proofs and kernel replay (`107` public theorems, `[]` axioms) |
| [`check.sh`](check.sh) | End-to-end verification script (Python 3-mode parity, C11 `-O3` + ASan/UBSan, Lean build, axioms, `leanchecker`) |

## Reproduction

```bash
cd studies/krawczyk-sylvester-morse-braid
./check.sh
```

To regenerate the canonical certificate directly in Python or C11:

```bash
CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 \
  python3 -I -B python/verify_krawczyk_morse.py --witness witness_int128.txt --json

cc -std=c11 -pedantic -Wall -Wextra -Werror -O3 -o /tmp/ksm src/krawczyk_sylvester_morse.c
/tmp/ksm --witness witness_int128.txt --bench 20000000
```

See [`STUDY.md`](STUDY.md) for the exact equations, witness tables, theorem inventory, and formalisation boundaries.
