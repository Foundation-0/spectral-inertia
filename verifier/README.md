# Verifying exact spectral records

Run from the repository root. Each checker reads one record from standard input.
Success prints `OK` and returns 0. Refusal returns 1 with no output. A record
certifies the problem **in the record**. When checking a separately supplied
problem, compare its inputs as well.

```sh
export CUDA_VISIBLE_DEVICES=""
tmp=$(mktemp -d)
gcc -std=c11 -O3 -Wall -Wextra -Werror verifier/check.c -o "$tmp/check"
for f in verifier/examples/*.cert; do
    python3 -I -B verifier/check.py < "$f" || exit 1
    "$tmp/check" < "$f" || exit 1
done
```

For a full replay with source mutation, sanitizers and deterministic output
comparison, keep the same temporary directory and run the following in Bash.

```bash
set -eu
sha256sum -c SHA256SUMS
replay_spectral_checks() {
    python3 "$@" run_all.py
    python3 "$@" tests/verify_certificates.py
}
replay_spectral_checks -I -B > "$tmp/normal"
replay_spectral_checks -I -O -B > "$tmp/optimized"
replay_spectral_checks -I -B -W error > "$tmp/strict"
cmp "$tmp/normal" "$tmp/optimized"
cmp "$tmp/normal" "$tmp/strict"
cat "$tmp/normal"
```

`run_all.py` runs the unit tests, legacy source mutations and benchmarks.
`tests/verify_certificates.py` independently builds the C checker with
`-O3 -Wall -Wextra -Werror` and again with address and undefined behavior
sanitizers. It checks each good and bad record against Python and both
binaries. A sanitizer diagnostic, unexpected exit or wrong stdout fails.
The additional mutation tests compile isolated Python modules and temporary
C programs, one source change at a time. Each fault must reverse a pristine
verdict. Crashes, compiler errors, duplicate mutations and missing sites fail
the run. Timing from the unit test runner goes to standard error.

## Grammar and limits

One ASCII line, single spaces between fields, one final LF and EOF. Maximum
65,536 bytes. A rational is a canonical decimal integer or `p/q` in lowest
terms with $q>1$. No leading zeros, signed zero, plus signs or alternative
spellings. A complex number is two rationals, real then imaginary. Matrices
are row-major, with both triangles present. Every claim is mandatory.
All inertia triples have order positive, negative, zero.

The C implementation uses checked signed `__int128` arithmetic with numerator
magnitudes and positive denominators at most $2^{127}-1$, including intermediates.
It reduces cross factors and compares rationals by Euclidean division.
Overflow gives a refusal, even when the displayed answers fit. The Python
record grammar limits the input and output tokens to that same range.
Python intermediates have arbitrary precision. Use the library functions
`spectral_certificate` and `schur_certificate` for larger problems. Generating
a record alone does not establish that all C intermediates will fit.

### Spectral records

```text
S n k a b matrix coefficients moments H G L distinct total left right cs R variance lower upper disc
```

* $1\le k\le n\le6$, $a<b$. The matrix has order $n$ over $\mathbb Q(i)$.
  Coefficients are $c_1,\ldots,c_n$ in descending order, omitting the leading
  one. Moments are $m_1,\ldots,m_{2k}$, omitting $m_0=n$.
* `H G L` are three inertia triples of the order-$k$ forms with respective
  weights $1,t^2,(t-a)(b-t)$. Counts are the distinct and total numbers
  inside $(a,b)$ followed by the two endpoint multiplicities.
* The final six rationals give the trace Cauchy–Schwarz bound, the projected
  rank bound $R_k$, population variance, sharp lower and upper bounds on
  **squared** spread, and discriminant. See the [proofs](../EXACT_SPECTRA.md).

C uses principal-minor sums to compute the coefficients of each real
symmetric form's characteristic polynomial. For the interval form it can
replace $t^i$ by $t^i-h_it^{i-2}$ in descending order. This is a unitriangular
congruence, so both inertia and determinant are preserved. For integral
moments it chooses the integer part of $m_{2i-2}/m_{2i-4}$ when defined,
near the minimizer of $\sum_\lambda(\lambda^i-h\lambda^{i-2})^2$.
This reduces intermediate growth on the dense regression cases.

### Box records

```text
B n m mode wall bounds matrix extrema inertias
```

* $2\le n\le4$, $1\le m\le2$. Bounds are $m$ pairs of strictly increasing
  rational endpoints. Each entry of the order-$n$ matrix begins with its
  nonzero term count. Each term consists of $m$ exponents in $\{0,1,2\}$
  followed by a complex coefficient. Exponent tuples increase strictly
  in lexicographic order. The zero polynomial is the single token `0`.
* Mode 0 requires a zero wall field. The last fields are $n$ pairs of
  minimum and maximum tensor Bernstein coefficients for successive leading
  determinants at their actual multidegrees, then one constant inertia.
* Mode 1 requires a wall $x_0=c$ meeting the box. The last extrema pair
  belongs to $\det M/(x_0-c)$. Inertias are three triples for the left,
  wall and right, including the adjacent continuation at an endpoint.
  Both modes require strict exclusion of zero from each reported hull.
  The Python API additionally supports a leading block of size greater
  than one via `block_size`.

```python
from fractions import Fraction as F
from spectral_inertia import MultiPoly, PolyMatrix, Qi, box_record, schur_certificate

x, y = MultiPoly.var(2, 0), MultiPoly.var(2, 1)
z = x + Qi(F(0), F(1))*y
d = x*x + y*y + (x - F(1, 2))*(1 + y*y)
M = PolyMatrix(2, [[MultiPoly.const(2, 1), z], [z.conj(), d]])
bounds = [(0, 1), (0, 1)]
print(schur_certificate(M, bounds, wall=F(1, 2)).inertias)
data = box_record(M, bounds, wall=F(1, 2))
```
