"""Replay the same valid and adversarial records through both checkers."""

from fractions import Fraction as F
from hashlib import sha256
import os
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from spectral_inertia import CertError, MultiPoly, PolyMatrix, Qi
from spectral_inertia.examples.cycles import cycle_pair
from spectral_inertia.records import box_record, spectrum_record, verify_record


def _diag(*values):
    return [[x if i == j else 0 for j in range(len(values))] for i, x in enumerate(values)]


def _box_samples():
    unit = Qi(F(0), F(1))
    t = MultiPoly.var(1, 0)
    one = MultiPoly.const(1, 1)
    zero = MultiPoly(1)
    yield box_record(PolyMatrix(1, [[one, zero], [zero, one]]), [(-1, 1)])
    yield box_record(PolyMatrix(1, [[one, t*unit], [-t*unit, t + t*t]]), [(-1, 1)], 0)
    yield box_record(PolyMatrix(1, [[one, t], [t, t*t - t]]), [(0, 1)], 0)
    yield box_record(PolyMatrix(1, [[-one, t], [t, one]]), [(-2, -1)])
    x, y = MultiPoly.var(2, 0), MultiPoly.var(2, 1)
    one, zero = MultiPoly.const(2, 1), MultiPoly(2)
    z, u = x + unit*y, x*x + y*y
    crossing = PolyMatrix(2, [[one, z], [z.conj(), u + (x - F(1, 2)) * (1 + y*y)]])
    yield box_record(crossing, [(F(-1, 3), F(3, 2)), (F(1, 2), 2)], F(1, 2))
    yield box_record(crossing, [(0, F(1, 2)), (0, 1)], F(1, 2))
    yield box_record(PolyMatrix(2, [[one, z], [z.conj(), u + 1]]), [(-10, 10)] * 2)
    yield box_record(PolyMatrix(2, [[one, z, zero], [z.conj(), u-1, unit*y],
                                    [zero, -unit*y, 2+x*x]]), [(0, 1)] * 2)
    yield box_record(PolyMatrix(2, [[-one, z, zero], [z.conj(), 1-u, y],
                                    [zero, y, y*y+(x+1)*(2+y)]]), [(-2, 1), (1, 2)], -1)
    # Dense, genuinely bivariate order four with high-degree minors.
    w = F(1, 8) * (x*y + unit*x*x*y*y)
    rows = [[w if i < j else w.conj() for j in range(4)] for i in range(4)]
    for i, row in enumerate(rows):
        row[i] = (2+i)*one + x*x + y*y
    yield box_record(PolyMatrix(2, rows), [(0, 1)] * 2)


def _spectral_samples():
    yield spectrum_record(_diag(-1, 2), -2, 3)
    yield spectrum_record(_diag(0), 0, 1)
    yield spectrum_record(_diag(F(-3, 5)), -1, F(-1, 2))
    yield spectrum_record(_diag(0, 0, 0), -1, 1)
    yield spectrum_record(_diag(-1, -1, 0, 0, 2, 2), -1, 2, 4)
    yield spectrum_record(_diag(-3, 1, 1, 2, 4), -1, 3, 1)
    yield spectrum_record(_diag(-1, 0, 1), -2, F(1, 3))  # zero first localizing pivot
    yield spectrum_record(_diag(-8, 3, 5), F(-4, 3), F(7, 2), 2)
    yield spectrum_record([[0, (1, 1)], [(1, -1), 0]], F(7, 5), F(10, 7))
    yield spectrum_record([[0, (1, 1), 1], [(1, -1), 0, (2, 3)], [1, (2, -3), 1]], 0, 3)
    yield spectrum_record([[F(-1, 2), (F(2, 3), F(1, 3))],
                           [(F(2, 3), F(-1, 3)), 1]], F(-4, 5), F(3, 2))
    for n in range(3, 7):
        for matrix in cycle_pair(n):
            yield spectrum_record(matrix, 0, F(12, n*n), (n+1)//2)


def _change(record, index, replacement):
    parts = record[:-1].split(b" ")
    parts[index] = replacement
    return b" ".join(parts) + b"\n"


def _dense_regressions():
    # These three inputs overflowed a naive power-basis window determinant.
    rng = random.Random(33)
    for index in range(69):
        mat = _diag(*(rng.randint(-2, 2) for _ in range(6)))
        for j in range(6):
            for h in range(j):
                x, y = rng.randint(-2, 2), rng.randint(-2, 2)
                mat[j][h], mat[h][j] = (x, y), (x, -y)
        if index in (31, 44, 68):
            yield spectrum_record(mat, F(-4, 3), F(7, 2))


def corpus() -> tuple[list[bytes], list[bytes]]:
    spectral, boxes = list(_spectral_samples()), list(_box_samples())
    s, b, wall = spectral[0], boxes[0], boxes[1]
    bad = [b"", b"\n", s[:-1], s + b"\n", s[:-1] + b"\r\n", b" " + s, s + s, s[:-1] + b" 0\n",
           s[:-1] + b" \n", s.replace(b" ", b"  ", 1), s.replace(b" ", b"\t", 1),
           s + b"\x00", s[:-1] + b"\x00\n", b"A" + s[1:], s[:-1] + b"q\n", b"0" * 65536 + b"\n"]
    for token in (b"00", b"-0", b"+0", b"0/2", b"0/1", b"0.0", b"0e0", b"0_0", b"nan",
                  b"1/-2", b"1/0", b"1/02", b"1/1", b"2/4", b"0/0", b"0x0", b"\xd9\xa0",
                  b"1" * 100, str(1 << 127).encode(), str(-(1 << 127)).encode()):
        bad.append(_change(s, 6, token))
    bad.extend([_change(s, 1, b"7"), _change(s, 2, b"0"), _change(s, 2, b"3"),
                _change(s, 2, b"3/2"), _change(s, 3, b"3"), _change(s, 3, b"4"),
                _change(s, 7, b"1"), _change(s, 8, b"-1"), _change(s, 6, b"1"),
                _change(s, 5, str((1 << 127) - 1).encode()), _change(b, 4, b"1"),
                _change(b, 3, b"2"), _change(b, 2, b"3"), _change(b, 5, b"1"),
                _change(b, 5, b"2"), _change(b, 8, b"3"), _change(b, 7, b"4"),
                _change(b, 11, b"1 1 2 0"), _change(b, 11, b"1 1 0 0"),
                _change(b, 7, b"2 0 1 0"), _change(b, 7, b"2 1 1 0"),
                _change(wall, 4, b"1/2"), _change(wall, 4, b"2"),
                _change(wall, 15, b"2"), _change(wall, 19, b"3 0 1 0")])
    # Matching but insufficient hulls: t^2 touches zero and t^2-1/4 changes
    # sign twice although both endpoints are positive.
    bad.extend([
        b"B 2 1 0 0 -1 1 1 0 1 0 0 0 1 2 1 0 1 1 -1 1 1 1 0\n",
        b"B 2 1 0 0 -1 1 1 0 1 0 0 0 2 0 -1/4 0 2 1 0 1 1 -5/4 3/4 1 1 0\n",
        _change(wall, 5, b"1/2"),  # exact factor, wall outside the box
        _change(s, 3, b"-02"), _change(s, 3, b"-4/2"),
        _change(s, 4, b"3/1"), _change(s, 4, b"03"),
    ])
    # Every output coordinate, including zero and repeated values, is binding.
    for record in (spectral[4], spectral[9], boxes[7], boxes[8]):
        parts = record[:-1].split(b" ")
        if parts[0] == b"S":
            n = int(parts[1])
            start = 5 + 2*n*n
        else:
            start = len(parts) - 2*int(parts[1]) - (9 if parts[3] == b"1" else 3)
        for i in range(start, len(parts)):
            bad.append(_change(record, i, str(F(parts[i].decode()) + 1).encode()))
            bad.append(b" ".join(parts[:i]) + b"\n")
    limit = (1 << 127) - 1
    dense = [[(i - 2 if i == j else ((i + j) % 3 - 1, (i - j) % 3 - (j - i) % 3))
              for j in range(6)] for i in range(6)]
    extra = [
        spectrum_record(_diag(0, 1), -1, F(4, 5)),
        spectrum_record(dense, F(-4, 3), F(7, 2)),
        spectrum_record([[0]], -limit, 0),
        spectrum_record([[0]], 0, F(1, limit)),
    ]
    # Legal input tokens whose products exceed the checked domain.
    bad.extend([_change(_change(s, 5, str(1 << 64).encode()), 11, str(-(1 << 63)).encode()),
                _change(_change(b, 9, str(limit).encode()), 15, b"2")])
    return spectral + boxes + extra + list(_dense_regressions()), bad


def replay(binary, records, accept):
    expected = (0, b"OK\n", b"") if accept else (1, b"", b"")
    for i, data in enumerate(records):
        try:
            verify_record(data)
            verified = True
        except CertError:
            verified = False
        if verified != accept:
            raise RuntimeError(f"unexpected Python verdict on record {i}, expected {accept}")
        result = subprocess.run([binary], input=data, capture_output=True, timeout=10)
        if (result.returncode, result.stdout, result.stderr) != expected:
            raise RuntimeError(f"unexpected verdict from {binary.name} for record {i}, expected {accept}: "
                               f"{result.returncode} {result.stdout!r} {result.stderr!r}")


def main():
    sys.path.insert(0, str(ROOT / "tests"))
    import mutate_c
    import mutate_python

    os.environ.update(CUDA_VISIBLE_DEVICES="", ASAN_OPTIONS="detect_leaks=1:halt_on_error=1",
                      UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")
    good, bad = corpus()
    if len(set(good + bad)) != len(good) + len(bad) or len(bad) < 80:
        raise RuntimeError("duplicate or missing controls")
    examples = sorted((ROOT / "verifier/examples").glob("*.cert"))
    if len(examples) != 4 or any(path.read_bytes() not in good for path in examples):
        raise RuntimeError("missing or stale certificate example")
    flags = ["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", str(ROOT / "verifier/check.c")]
    with TemporaryDirectory() as tmp:
        for name, args in (
            ("optimized", ["-O3"]),
            ("sanitized", ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                           "-fno-omit-frame-pointer", "-fno-pie", "-no-pie"]),
        ):
            binary = Path(tmp) / name
            subprocess.run([*flags, *args, "-o", binary], check=True)
            replay(binary, good, True)
            replay(binary, bad, False)
    python_kills = mutate_python.run(good, bad)
    c_kills = mutate_c.run(good, bad)
    digest = sha256()
    for data in good + bad:
        digest.update(len(data).to_bytes(4, "big"))
        digest.update(data)
    print(f"Python and C (optimized and sanitized) each accepted {len(good)} valid records, "
          f"rejected {len(bad)} invalid records")
    print(f"Source mutants killed: Python {python_kills}/{python_kills}, C {c_kills}/{c_kills}")
    print(f"Corpus SHA256 {digest.hexdigest()}")


if __name__ == "__main__":
    main()
