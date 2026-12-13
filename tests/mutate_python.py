"""Single-site faults tested by the public certificate reader in isolated modules."""

from __future__ import annotations

from pathlib import Path
import sys
from types import ModuleType
from unittest.mock import patch


# Each pair replaces one unique expression. Include both mathematical errors
# and weakened guards so that the controls must expose errors in both directions.
FAULTS = {
    "dual_oracle": (
        ("a[0] * b[0] - a[1] * b[1]", "a[0] * b[0] + a[1] * b[1]"),
        ("a[0] * b[1] + a[1] * b[0]", "a[0] * b[1] - a[1] * b[0]"),
        ("if aik[0] == 0 and aik[1] == 0:", "if aik[0] == 0 or aik[1] == 0:"),
        ("bkj = B[k][j]", "bkj = B[j][k]"),
        ("_ct_add(out[i][j], _ct_mul(aik, bkj))", "_ct_mul(aik, bkj)"),
        ("H[i][j][1] != -H[j][i][1]", "H[i][j][1] != H[j][i][1]"),
        ("coeffs.append(-tr_re)", "coeffs.append(tr_re)"),
        ("ck_prev = coeffs[-1]", "ck_prev = coeffs[0]"),
        ("shifted[i][i][0] + ck_prev", "shifted[i][i][0] - ck_prev"),
        ("B = _ct_mat_mul(H, shifted)", "B = _ct_mat_mul(B, shifted)"),
        ("coeffs.append(-tr_re / Fraction(k))", "coeffs.append(-tr_re)"),
        ("cn if i == j else Fraction(0)", "cn if i != j else Fraction(0)"),
    ),
    "hermite": (
        # Newton recurrence and signed subresultants.
        ("m = [Fraction(n)]", "m = [Fraction(1)]"),
        ("j * p[j] if j <= n", "p[j] if j <= n"),
        ("min(n + 1, j)", "min(n, j)"),
        ("p[h] * m[j - h]", "p[h] * m[j - 1]"),
        ("m.append(-total)", "m.append(total)"),
        ("len(chain[-1]) > 1", "len(chain[-1]) > 2"),
        ("rem[0] < 0", "rem[0] > 0"),
        ("(v[0] / u[0]) ** 2", "v[0] / u[0]"),
        ("-scale * c for c in rem", "scale * c for c in rem"),
        # One-sided signs, endpoint masses and repeated roots.
        ("factor *= side", "factor = side"),
        ("factor * value", "value"),
        ("_variation(chain, a, 1)", "_variation(chain, a, -1)"),
        ("_variation(chain, b, -1)", "_variation(chain, b, 1)"),
        ("distinct = inside", "distinct = inside + 1"),
        ("poly[0] for poly in chain", "poly[-1] for poly in chain"),
        ("total += inside", "total = inside"),
        ("left += _eval(chain[0], a)", "left = _eval(chain[0], a)"),
        ("right += _eval(chain[0], b)", "right = _eval(chain[0], b)"),
        ("p = tuple(_poly_monic(chain[-1]))", "p = (Fraction(1),)"),
        # Gram elimination and interval localizer.
        ("m[i + j + offset]", "m[i + j]"),
        ("minors[-1] * pivot", "pivot"),
        ("factor = g[j][i] / pivot", "factor = g[j][i]"),
        ("g[j][h] -= factor * g[i][h]", "g[j][h] += factor * g[i][h]"),
        ("(a + b) * m[i + 1]", "(a - b) * m[i + 1]"),
        ("- a * b * m[i]", "+ a * b * m[i]"),
        ("- m[i + 2]", "- m[i + 1]"),
        ("values[i:i+k]", "values[:k]"),
        ("_gram_minors(m, k, 2)", "_gram_minors(m, k, 1)"),
        ("r = len(gram) - 1", "r = max(0, len(gram) - 2)"),
        ("h[r + 1] / gram[r]", "h[r] / gram[r]"),
        ("if r < d else Fraction(0)", "if r < d else Fraction(1)"),
        ("m[0] - residual", "m[0] + residual"),
        ("_window_inertia(m, n, a, b)", "_window_inertia(m, k, a, b)"),
        ("window = full if k == n", "window = full if k <= n"),
        ("n - d + (counts.left > 0)", "n - d + counts.left"),
        # Truncation, rank, spread and discriminant.
        ("m[2] / n - (m[1] / n) ** 2", "m[2] / n - m[1] ** 2 / n"),
        ("m[:2*k + 1]", "m[:2*k]"),
        ("min(k, d)", "d"),
        ("max(0, k - d)", "max(0, n - d)"),
        ("(r, 0, k - r)", "(r, k - r, 0)"),
        ("m[1] ** 2 / m[2]", "m[1] / m[2]"),
        ("if m[2] else Fraction(0)", "if m[2] else Fraction(1)"),
        ("(n**2 // 4)", "(n**2 / Fraction(4))"),
        ("2 * n * variance", "2 * (n - 1) * variance"),
        ("h[n] if d == n", "h[d] if d <= n"),
    ),
    "box_certifier": (
        # Power-basis translation, Bernstein conversion and tensor bounds.
        ("w = b - a", "w = b + a"),
        ("a_pows[k - 1] * a", "a_pows[k - 1] * b"),
        ("w_pows[k - 1] * w", "w_pows[k - 1] * b"),
        ("cr = coeffs[r]", "cr = coeffs[m-r]"),
        ("for s in range(r + 1):", "for s in range(r):"),
        ("c_tilde[s] += cr", "c_tilde[s] = cr"),
        ("a_pows[r - s]", "a_pows[r]"),
        ("w_pows[s]", "w_pows[r]"),
        ("for s in range(j + 1):", "for s in range(j):"),
        ("acc += c_tilde[s]", "acc = c_tilde[s]"),
        ("tensor[idx] += coef", "tensor[idx] -= coef"),
        ("for axis in range(d):", "for axis in range(d - 1):"),
        ("QInterval(min(tensor), max(tensor))", "QInterval(min(tensor), min(tensor))"),
        ("tuple(a + b for a, b in zip(e1, e2))", "tuple(max(a,b) for a,b in zip(e1,e2))"),
        ("out.get(e, ZERO) + c1 * c2", "c1 * c2"),
    ),
    "schur_box": (
        # Bordering, factorization of the wall and Schur inertia addition.
        ("a * b for a, b in zip(row, vector)", "a * b.conj() for a, b in zip(row, vector)"),
        ("q = p + [zero]", "q = [zero] + p"),
        ("q[j + 1] -= row[k] * c", "q[j + 1] += row[k] * c"),
        ("u = [r[k] for r in leading]", "u = [r[0] for r in leading]"),
        ("q[j + 2] -= dot(row, v)", "q[j + 2] += dot(row, v)"),
        ("if j + 1 < k:", "if j + 2 < k:"),
        ("dot(r, v) + p[j + 1] * b", "dot(r, v) - p[j + 1] * b"),
        ("k % 2 == 0", "k % 2 == 1"),
        ("z, w = Qi(Fraction(0)), Qi(wall)", "z, w = Qi(Fraction(0)), Qi(-wall)"),
        ("carry = terms.get(j, z) + w * carry", "carry = w * carry - terms.get(j, z)"),
        ("quotient[(j - 1,) + rest]", "quotient[(j,) + rest]"),
        ("(terms.get(0, z) + w * carry).is_zero()", "True"),
        ("box[0].lo <= wall <= box[0].hi", "box[0].lo < wall < box[0].hi"),
        ("if k < s:", "if k <= s:"),
        ("if k == n and wall is not None:", "if k < n and wall is not None:"),
        ("not hull.contains_zero()", "True"),
        ("(hull.lo, hull.hi)", "(hull.hi, hull.lo)"),
        ("hull.lo > 0", "hull.lo < 0"),
        ("previous = 1  #", "previous = -1  #"),
        ("if sign == previous:", "if sign != previous:"),
        ("previous = sign\n", "previous = 1\n"),
        ("((pos, neg, 0),)", "((neg, pos, 0),)"),
        ("(pos + 1, neg, 0)", "(pos, neg, 0)"),
        ("(pos, neg + 1, 0)", "(pos, neg + 1, 1)"),
        ("if final == previous else", "if final != previous else"),
        ("(left, (pos, neg, 1), right)", "(left, (pos, neg, 0), right)"),
    ),
    "records": (
        ("s.coefficients[1:]", "s.coefficients[:-1]"),
        ("s.moments[1:]", "s.moments[:-1]"),
        ("yield from s.hankel", "yield from s.square"),
        ("yield from s.window", "yield from reversed(s.window)"),
        ("s.count.distinct, s.count.total", "s.count.total, s.count.distinct"),
        ("s.cauchy, s.rank_bound", "s.rank_bound, s.cauchy"),
        ("yield from pair", "yield from reversed(pair)"),
        ("yield from triple", "yield from reversed(triple)"),
        ("Qi(self.rational(), self.rational())", "Qi(-self.rational(), self.rational())"),
        ("exp > previous", "True"),
        ('not z.is_zero(), "RECORD_ZERO"', 'True, "RECORD_ZERO"'),
        ("crossing or wall == 0", "True"),
        ("wall if crossing else None", "wall if wall else None"),
        ("reader.rational() == value", "reader.rational() is not None"),
        ("next(reader.fields, None) is None", "True"),
    ),
}

MODULES = ("exact_qi", "higher_moments", "dual_oracle", "box_certifier", "schur_box",
           "hermite", "records")


def _first_flip(code, good, bad) -> bool | None:
    """Only a changed verdict kills a mutant. Unexpected exceptions propagate."""
    package = ModuleType("_trial")
    package.__path__ = []
    with patch.dict(sys.modules, {package.__name__: package}):
        for name in MODULES:
            module = ModuleType(f"{package.__name__}.{name}")
            module.__package__ = package.__name__
            sys.modules[module.__name__] = module
            setattr(package, name, module)
            exec(code[name], module.__dict__)
        for records, expected in ((good, True), (bad, False)):
            for data in records:
                try:
                    package.records.verify_record(data)
                    accepted = True
                except package.exact_qi.CertError:
                    accepted = False
                if accepted != expected:
                    return accepted
    return None


def run(good: list[bytes], bad: list[bytes]) -> int:
    """Replay each source fault until a pristine-control verdict is reversed."""
    root = Path(__file__).resolve().parents[1] / "spectral_inertia"
    sources = {name: (root / f"{name}.py").read_text(encoding="utf-8") for name in MODULES}
    code = {name: compile(src, f"{name}.py", "exec") for name, src in sources.items()}
    if not good or not bad or _first_flip(code, good, bad) is not None:
        raise RuntimeError("missing or mislabeled mutation controls")
    seen = set()
    bypasses = 0
    for name, changes in FAULTS.items():
        for before, after in changes:
            src = sources[name]
            if src.count(before) != 1 or before == after:
                raise RuntimeError(f"stale mutation anchor in {name}: {before!r}")
            changed = src.replace(before, after)
            if changed in seen:
                raise RuntimeError(f"duplicate mutation in {name}: {before!r}")
            seen.add(changed)
            mutant = compile(changed, f"{name}.py", "exec")
            flip = _first_flip({**code, name: mutant}, good, bad)
            if flip is None:
                raise RuntimeError(f"surviving mutation in {name}: {before!r}")
            bypasses += flip
    if len(seen) < 80 or not bypasses:
        raise RuntimeError("insufficient source mutations or missing false acceptances")
    return len(seen)
