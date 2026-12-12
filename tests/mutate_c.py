"""Compile single-source faults in isolation and require clean verdict flips."""
from __future__ import annotations

import re
import subprocess
import tempfile
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1] / "verifier"

# A replacement must match exactly once. Keep all altered loops in bounds
# and all rational denominators positive, even in the faulty programs.
ARITHMETIC = (
    ("-x.n, x.d", "x.n, x.d"),
    ("a.n == b.n && a.d == b.d", "a.n == b.n || a.d == b.d"),
    ("u < v ? -order : order", "u > v ? -order : order"),
    ("if (!a.n) return b;", "if (!a.n) return a;"),
    ("if (!b.n) return a;", "if (!b.n) return b;"),
    ("qadd(a, qneg(b))", "qadd(a, b)"),
    ("if (!a.n || !b.n) return ZERO;", "if (!a.n || !b.n) return ONE;"),
    ("qmul(a, b.n < 0 ? (Q){-b.d, -b.n} : (Q){b.d, b.n})", "qmul(a, b)"),
    ("qsub(a.re, b.re)", "qadd(a.re, b.re)"),
    ("qneg(a.im)", "a.im"),
    ("qsub(qmul(a.re, b.re), qmul(a.im, b.im))",
     "qadd(qmul(a.re, b.re), qmul(a.im, b.im))"),
    ("qadd(qmul(a.re, b.im), qmul(a.im, b.re))",
     "qsub(qmul(a.re, b.im), qmul(a.im, b.re))"),
    ("(C){re, read_q()}", "(C){read_q(), re}"),
    ("s > *start && (**start != '0' || s == *start + 1)", "s > *start"),
    ("d > 1 && gcd(n, d) == 1", "d >= 1 && gcd(n, d) == 1"),
)

SPECTRUM = (
    ("minor[0][0] = (C){ONE, ZERO}", "minor[0][0] = CZERO"),
    ("bool plus = true", "bool plus = false"),
    ("int k = 0; k < d;", "int k = 1; k < d;"),
    ("row == j", "row != j"),
    ("plus = !plus", "plus = true"),
    ("minor[all][n - j]", "minor[all][j]"),
    ("m[0] = q(n)", "m[0] = ONE"),
    ("j <= n ? qmul", "j < n ? qmul"),
    ("qmul(q(j), c[j])", "qmul(ONE, c[j])"),
    ("h < j && h <= n", "h < j && h < n"),
    ("qadd(total,", "qsub(total,"),
    ("m[j] = qneg(total)", "m[j] = total"),
    ("shifted[0] = ONE", "shifted[0] = ZERO"),
    ("shifted[j] = qadd", "shifted[j] = qsub"),
    ("shifted[0] = qadd", "shifted[0] = qsub"),
    ("*at < n && !shifted", "*at < n && shifted"),
    ("bool negative = false", "bool negative = true"),
    ("j >= *at", "j > *at"),
    ("negative != sign", "negative == sign"),
    ("negative = sign", "negative = !sign"),
    ("linear = qadd", "linear = qsub"),
    ("constant = qneg(qmul(a, b))", "constant = qmul(a, b)"),
    ("g[k][j] = m[j + 1]", "g[k][j] = m[j]"),
    ("int h = i + j", "int h = (i + j) / 2"),
    ("g[i][j] = m[h];", "g[i][j] = m[h + 1];"),
    ("g[i][j] = m[h + 2]", "g[i][j] = m[h]"),
    ("else g[i][j] = qsub", "else g[i][j] = qadd"),
    ("minors[0] = ONE", "minors[0] = ZERO"),
    ("add = !add", "add = true"),
    ("e[d] = qadd", "e[d] = qsub"),
    ("bool previous = false", "bool previous = true"),
    ("if (!e[d].n) continue", "if (!e[d].n) break"),
    ("r.zero = k - d", "r.zero = k - d + 1"),
    ("k - r.pos - r.zero", "k - r.pos"),
    ("if (w == SQUARE && r.pos)", "if (w == SQUARE && r.pos > 1)"),
    ("(1 << r.pos) - 1", "(1 << r.pos) - 2"),
    ("g[k][k] = ZERO", "g[k][k] = ONE"),
    ("mask | (1 << k)", "mask"),
    ("r.gain = qdiv", "r.gain = qmul"),
    ("if (k < n)", "if (k > n)"),
    ("beyond_a - beyond_b - right", "beyond_a - beyond_b + right"),
    ("mean = qdiv", "mean = qmul"),
    ("variance = qsub", "variance = qadd"),
    ("q(n * n / 4)", "q(n * n / 2)"),
    ("q(2 * n)", "q(n)"),
)

BOX = (
    ("minus = !minus", "minus = false"),
    ("d[0].v[0][0].re", "d[0].v[0][0].im"),
    ("Q value = power[degree - d]", "Q value = power[d]"),
    ("qmul(lo, beta[i])", "qmul(qneg(lo), beta[i])"),
    ("qmul(hi, beta[i - 1])", "qmul(qneg(hi), beta[i - 1])"),
    ("if (i < d)", "if (i + 1 < d)"),
    ("if (i > 0)", "if (i > 1)"),
    ("carry = qadd", "carry = qsub"),
    ("divide ? carry : z.re", "z.re"),
    ("qcmp(beta[j], min) < 0", "qcmp(beta[j], min) > 0"),
    ("qcmp(beta[j], max) > 0", "qcmp(beta[j], max) < 0"),
    ("positive = 0, previous = 1", "positive = 0, previous = -1"),
    ("positive += sign == previous", "positive += sign != previous"),
    ("positive + (sign != previous)", "positive + (sign == previous)"),
    ("box_inertia(n, positive, 1)", "box_inertia(n, positive, 0)"),
)

EDITS = {"common.h": ARITHMETIC, "check.c": SPECTRUM, "box.h": BOX}
GUARDS = {
    "common.h": ("n > 0", "!*s"),
    "check.c": ("!cursor", "ceq(matrix[i][j], cconj(matrix[j][i]))"),
    "box.h": ("3 * i + j > last", "!ceq(z, CZERO)", "wall.n == 0",
              "carry.n == 0", "ceq(a[i][j].v[u][v], cconj(a[j][i].v[u][v]))"),
}


def _edits(name: str, source: str):
    yield from EDITS[name]
    for test in GUARDS[name]:
        yield f"require({test});", f"(void)({test});"
    # Delete one certificate check at a time, preserving token alignment.
    if name != "common.h":
        fields = re.findall(r"\bexpect_q\(([^;\n]+)\);", source)
        if len(fields) != {"check.c": 15, "box.h": 5}[name]:
            raise RuntimeError(f"certificate field layout changed in {name}")
        for expr in fields:
            yield f"expect_q({expr});", f"((void)({expr}), (void)read_q());"


def _execute(label: str, cmd, **kwargs):
    try:
        return subprocess.run(cmd, capture_output=True, **kwargs)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise RuntimeError(f"failed to run {label}") from error


def _compile(directory: Path, label: str) -> Path:
    binary = directory / "check"
    result = _execute(
        label, ["gcc", "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror",
         "check.c", "-o", str(binary)],
        cwd=directory, timeout=30,
    )
    if result.returncode:
        raise RuntimeError(f"compile failure for {label}\n{result.stderr.decode()}")
    return binary


def _flip(binary: Path, controls, label: str):
    for index, (record, expected) in enumerate(controls):
        result = _execute(label, [binary], input=record, timeout=5)
        verdict = (result.returncode, result.stdout, result.stderr)
        if verdict not in ((0, b"OK\n", b""), (1, b"", b"")):
            raise RuntimeError(f"unclean verdict for {label} on record {index}: {verdict!r}")
        if (result.returncode == 0) != expected:
            return index
    return None


def run(good: list[bytes], bad: list[bytes]) -> int:
    """Return the number killed. Any survivor, crash or compiler error fails."""
    controls = [(record, True) for record in good] + [(record, False) for record in bad]
    seen = set()
    survivors = []
    bypasses = 0
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        files = {name: (SOURCE / name).read_text() for name in EDITS}
        for name, source in files.items():
            (directory / name).write_text(source)
        index = _flip(_compile(directory, "original"), controls, "original")
        if index is not None:
            raise RuntimeError(f"pristine C verifier failed on record {index}")
        for name, source in files.items():
            for before, after in _edits(name, source):
                label = f"{name} {before} -> {after}"
                if source.count(before) != 1 or before == after:
                    raise RuntimeError(f"invalid mutation site {label}")
                mutant = source.replace(before, after)
                if (name, mutant) in seen:
                    raise RuntimeError(f"duplicate mutation {label}")
                seen.add((name, mutant))
                (directory / name).write_text(mutant)
                index = _flip(_compile(directory, label), controls, label)
                if index is None:
                    survivors.append(label)
                elif index >= len(good) and before.startswith("require("):
                    bypasses += 1
            (directory / name).write_text(source)
    if survivors or len(seen) < 80 or not bypasses:
        raise RuntimeError(f"{len(seen)} mutants, {bypasses} bypasses, survivors {survivors}")
    return len(seen)
