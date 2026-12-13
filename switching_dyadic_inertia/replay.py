"""Linux replay. Keep all generated files in a temporary directory."""
import ast
from hashlib import sha256
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from time import monotonic_ns


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(*cmd, limit=350):
    with TemporaryFile() as out, TemporaryFile() as err:
        actions = [(os.POSIX_SPAWN_DUP2, out.fileno(), 1),
                   (os.POSIX_SPAWN_DUP2, err.fileno(), 2)]
        pid = os.posix_spawnp(cmd[0], cmd, os.environ, file_actions=actions)
        _, status, usage = os.wait4(pid, 0)
        out.seek(0)
        err.seek(0)
        data, log = out.read(), err.read()
    name = ' '.join(cmd)
    print(f"{name}   {usage.ru_maxrss} KiB", flush=True)
    if status:
        sys.stderr.buffer.write(data + log)
        raise RuntimeError(f"{name} failed with wait status {status}")
    require(usage.ru_maxrss < limit*1024, f"{name} exceeded {limit} MiB")
    return data, log


def python_checks():
    for path in Path('.').glob('*.py'):
        nodes = ast.walk(ast.parse(path.read_bytes()))
        require(not any(isinstance(n, ast.Assert) for n in nodes), f"bare assertion in {path}")
    baseline = None
    modes = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
    for mode in modes:
        output, err = run(sys.executable, *mode, "check.py")
        require(not err, err)
        if baseline is None:
            baseline = output
        require(output == baseline, "Python output mismatch")
    print(baseline.decode().strip(), sha256(baseline).hexdigest())
    return baseline


def c_checks(build, expected):
    cc = os.environ.get("CC", "gcc")
    flags = ("-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror", "-Wconversion")
    stats = []
    for opts in (("-O3",), ("-O1", "-g", "-fsanitize=address,undefined",
                            "-fno-sanitize-recover=all", "-fno-omit-frame-pointer")):
        exe = str(build / "engine")
        run(cc, *flags, *opts, "engine.c", "-o", exe)
        start = monotonic_ns()
        output, log = run(exe, "--bench")
        elapsed = monotonic_ns() - start
        require(output == expected, "C output mismatch")
        print(log.decode().strip())
        match = re.fullmatch(rb"checks=(\d+) passes=(\d+) checksum=([0-9a-f]{16}) "
                             rb"checks_per_cpu_second=(\d+)\n", log)
        require(match, log)
        stats.append(match.groups()[:3])
        wall_rate = int(match[1])*10**9 // elapsed
        print(f"checks_per_wall_second={wall_rate} including process startup")
        require(int(match[1]) == 2*sum(4**k for k in range(13)), "benchmark coverage")
        if opts[0] == "-O3":
            require(min(wall_rate, int(match[4])) >= 10_000_000, "throughput below target")
    require(stats[0] == stats[1], "benchmark mismatch")


def lean_checks(build):
    total = 0
    for module in ("Dual", "Tiles"):
        src = Path(module + ".lean")
        names, scope = [], []
        for line in src.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            elif line.startswith("end "):
                require(scope.pop() == line.split()[1], "namespace mismatch")
            elif line.startswith("theorem "):
                names.append(".".join([*scope, line.split()[1]]))
        target = str(build / (module + ".olean"))
        out, err = run("lean", "-j1", "-o", target, str(src), limit=250)
        expected = [f"'{name}' does not depend on any axioms" for name in names]
        require(names and not err and sorted(out.decode().splitlines()) == sorted(expected),
                f"unexpected audit output {out!r} {err!r}")
        run("leanchecker", "--fresh", module, limit=250)
        total += len(names)
        print(f"{module}   {len(names)} theorems, no axioms")
    print(f"{total} theorems replayed")


def main():
    os.chdir(Path(__file__).resolve().parent)
    with TemporaryDirectory() as folder:
        os.environ.update(CUDA_VISIBLE_DEVICES="", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
                          PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="1", LEAN_PATH=folder)
        expected = python_checks()
        c_checks(Path(folder), expected)
        lean_checks(Path(folder))


if __name__ == "__main__":
    main()
