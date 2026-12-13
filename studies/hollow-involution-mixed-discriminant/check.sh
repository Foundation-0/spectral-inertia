#!/usr/bin/env bash
set -euo pipefail

ALLOW_PARTIAL=0
for arg in "$@"; do
    case "$arg" in
        --allow-partial)
            ALLOW_PARTIAL=1
            ;;
        -h|--help)
            echo "Usage: $0 [--allow-partial]"
            echo "  Default mode fails closed if lake or leanchecker is missing."
            echo "  --allow-partial allows skipping missing Lean tools and reports partial status."
            echo "  LEAN_BUILD_LOCK may override the lock path; it must target a regular file"
            echo "  (or new path) in a trusted parent directory."
            exit 0
            ;;
        *)
            echo "ERROR: unknown argument: $arg" >&2
            exit 2
            ;;
    esac
done

export CUDA_VISIBLE_DEVICES=""
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1

STUDY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT
LEAN_LOCK_FILE="${LEAN_BUILD_LOCK:-$STUDY_DIR/lean/.lake/build.lock}"
SKIPPED_CHECKS=""

echo "[1/6] Checking Python AST for bare assert statements..."
python3 -I -B - "$STUDY_DIR/python" << 'PY'
import ast, sys
from pathlib import Path
py_dir = Path(sys.argv[1])
checked = 0
for path in sorted(py_dir.glob("*.py")):
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    if asserts:
        raise SystemExit(f"Bare assert statement(s) found in {path.name} at lines: {asserts}")
    checked += 1
print(f"  0 bare assert statements across {checked} Python files.")
PY

echo "[2/6] Running exact-Q Python verifier in 3 isolated modes (-I -B, -I -O -B, -I -B -W error)..."
python3 -I -B "$STUDY_DIR/python/verify_hollow_mixed_disc.py" --json > "$TMPDIR/py_ib.json"
python3 -I -O -B "$STUDY_DIR/python/verify_hollow_mixed_disc.py" --json > "$TMPDIR/py_iob.json"
python3 -I -B -W error "$STUDY_DIR/python/verify_hollow_mixed_disc.py" --json > "$TMPDIR/py_werr.json"

cmp -s "$TMPDIR/py_ib.json" "$TMPDIR/py_iob.json"
cmp -s "$TMPDIR/py_ib.json" "$TMPDIR/py_werr.json"
cmp -s "$TMPDIR/py_ib.json" "$STUDY_DIR/certificate.json"
python3 -I -B "$STUDY_DIR/python/verify_hollow_mixed_disc.py" --verify "$STUDY_DIR/certificate.json" >/dev/null
CERT_SHA="$(sha256sum "$STUDY_DIR/certificate.json" | awk '{print $1}')"
echo "  3-mode Python parity PASS (SHA-256: $CERT_SHA)"

echo "[3/6] Running inline (16) and single-site source (20) mutation suites..."
python3 -I -B "$STUDY_DIR/python/verify_hollow_mixed_disc.py" --mutate
python3 -I -B "$STUDY_DIR/python/run_mutation_suite.py"

echo "[4/6] Compiling and running strict ISO C11 verifier (-O3 and ASan+UBSan, pure 64-bit)..."
if grep -q "__int128" "$STUDY_DIR/src/hollow_mixed_disc_cert.c"; then
    echo "ERROR: non-standard 128-bit extension found in C11 source" >&2
    exit 1
fi
CC="${CC:-cc}"
"$CC" -std=c11 -Wall -Wextra -Werror -pedantic -O3 \
    -o "$TMPDIR/hmd_o3" "$STUDY_DIR/src/hollow_mixed_disc_cert.c"
O3_RC=0
"$TMPDIR/hmd_o3" --bench 2000 > "$TMPDIR/c_o3.json" 2> "$TMPDIR/c_o3.err" || O3_RC=$?
if [ -s "$TMPDIR/c_o3.err" ]; then
    cat "$TMPDIR/c_o3.err"
fi
if [ "$O3_RC" -ne 0 ]; then
    echo "ERROR: C11 -O3 execution failed (rc=$O3_RC)." >&2
    exit "$O3_RC"
fi
cmp -s "$TMPDIR/py_ib.json" "$TMPDIR/c_o3.json"

"$CC" -std=c11 -Wall -Wextra -Werror -pedantic -O1 -g \
    -fsanitize=address,undefined -fno-sanitize-recover=all \
    -o "$TMPDIR/hmd_asan" "$STUDY_DIR/src/hollow_mixed_disc_cert.c"
ASAN_RC=0
"$TMPDIR/hmd_asan" > "$TMPDIR/c_asan.json" 2> "$TMPDIR/c_asan.err" || ASAN_RC=$?
if [ -s "$TMPDIR/c_asan.err" ]; then
    echo "ERROR: sanitizer produced stderr output:" >&2
    cat "$TMPDIR/c_asan.err" >&2
fi
if [ "$ASAN_RC" -ne 0 ] || [ -s "$TMPDIR/c_asan.err" ]; then
    echo "ERROR: ASan+UBSan execution failed (rc=$ASAN_RC)." >&2
    exit 1
fi
cmp -s "$TMPDIR/py_ib.json" "$TMPDIR/c_asan.json"
echo "  C11 -O3 and ASan+UBSan (-fno-sanitize-recover=all, 0 stderr) byte-identical to Python and certificate.json."

echo "[5/6] Verifying Pure-Init Lean 4.36.0 module (zero axioms, elaborated-env public + private theorem coverage)..."
if command -v lake >/dev/null 2>&1; then
    if [ -z "${LEAN_BUILD_LOCK:-}" ]; then
        mkdir -p "$STUDY_DIR/lean/.lake"
    fi
    LEANCHECKER_BIN="${LEANCHECKER_BIN:-$(command -v leanchecker || true)}"
    if [ -z "$LEANCHECKER_BIN" ] && [ -x "$HOME/.local/bin/leanchecker" ]; then
        LEANCHECKER_BIN="$HOME/.local/bin/leanchecker"
    fi
    python3 -I -B - "$STUDY_DIR/lean" "$LEAN_LOCK_FILE" "$LEANCHECKER_BIN" "$ALLOW_PARTIAL" "$TMPDIR/skipped_lean" << 'PY'
import errno, fcntl, os, re, stat, subprocess, sys
from pathlib import Path

lean_dir = Path(sys.argv[1])
lock_path = sys.argv[2]
leanchecker_bin = sys.argv[3]
allow_partial = int(sys.argv[4]) == 1
skipped_file = Path(sys.argv[5])

if not lock_path:
    raise SystemExit("ERROR: LEAN_BUILD_LOCK must not be empty.")

# Atomically open lock file without following symlinks and without blocking on
# FIFOs, then verify the opened descriptor is a regular file before flock(2).
open_flags = os.O_WRONLY | os.O_CREAT | os.O_APPEND | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
lock_fd = -1
try:
    try:
        lock_fd = os.open(lock_path, open_flags, 0o600)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise SystemExit(f"ERROR: LEAN_BUILD_LOCK must not be a symlink: {lock_path}") from None
        if exc.errno == errno.EISDIR:
            raise SystemExit(f"ERROR: LEAN_BUILD_LOCK must not be a directory: {lock_path}") from None
        if exc.errno == errno.ENXIO:
            raise SystemExit(f"ERROR: LEAN_BUILD_LOCK must be a regular file (refused non-regular/FIFO): {lock_path}") from None
        raise SystemExit(f"ERROR: cannot open LEAN_BUILD_LOCK ({lock_path}): {exc.strerror}") from None

    st = os.fstat(lock_fd)
    if not stat.S_ISREG(st.st_mode):
        raise SystemExit(f"ERROR: LEAN_BUILD_LOCK must be a regular file: {lock_path}")

    fcntl.flock(lock_fd, fcntl.LOCK_EX)

    subprocess.run(["lake", "build"], cwd=str(lean_dir), check=True, close_fds=True)

    lean_files = sorted(lean_dir.rglob("*.lean"))
    for lf in lean_files:
        if ".lake" in lf.parts:
            continue
        src = lf.read_text(encoding="utf-8")
        no_comments = re.sub(r"/-.*?-/", "", re.sub(r"--[^\n]*", "", src), flags=re.S)
        for bad in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bClassical\b"):
            if re.search(bad, no_comments):
                raise SystemExit(f"Forbidden token matched in {lf.name}: {bad}")

    basic_file = lean_dir / "HollowMixedDisc" / "Basic.lean"
    if not basic_file.exists():
        raise SystemExit("Missing HollowMixedDisc/Basic.lean")
    verify_file = lean_dir / "VerifyAxioms.lean"
    if not verify_file.exists():
        raise SystemExit("Missing VerifyAxioms.lean")

    # Extract every user public AND private theorem directly from Lean's elaborated
    # environment (handles Unicode identifiers, modifiers, multiline declarations)
    # and confirm zero axioms on both public and private user theorems.
    env_query = r"""
import Lean
import HollowMixedDisc.Basic

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `HollowMixedDisc.Basic
    | throwError "module HollowMixedDisc.Basic not found"
  let mdata := env.header.moduleData[idx]!
  for name in mdata.constNames do
    match env.find? name with
    | some (.thmInfo _) =>
      if isPrivateName name then
        match privateToUserName? name with
        | some userName =>
          if !userName.isInternalDetail && (env.getProjectionFnInfo? name).isNone then
            let axs ← collectAxioms name
            if !axs.isEmpty then
              throwError s!"private theorem {userName} depends on axioms: {axs}"
            IO.println s!"PRIV_THM:{userName}"
        | none => pure ()
        continue
      if name.isInternalDetail then
        continue
      if (env.getProjectionFnInfo? name).isSome then
        continue
      let isCompilerAux : Bool :=
        match name with
        | .str parent s =>
          let parentIsInd :=
            match env.find? parent with
            | some (.inductInfo _) => true
            | _ => false
          (env.isConstructor parent && (s == "inj" || s == "injEq" || s == "sizeOf_spec")) ||
          (isAuxRecursor env parent && s == "eq") ||
          (parentIsInd && (s == "noConfusion" || s == "sizeOf_spec"))
        | _ => false
      if isCompilerAux then
        continue
      let axs ← collectAxioms name
      if !axs.isEmpty then
        throwError s!"theorem {name} depends on axioms: {axs}"
      IO.println s!"PUB_THM:{name}"
    | _ => pure ()
"""
    qproc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=env_query,
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        check=True,
        close_fds=True,
    )
    if qproc.stderr.strip():
        raise SystemExit(f"Unexpected stderr during Lean environment inspection:\n{qproc.stderr}")

    expected_list = []
    private_list = []
    for ln in qproc.stdout.splitlines():
        s = ln.strip()
        if not s:
            continue
        if s.startswith("PUB_THM:"):
            expected_list.append(s[len("PUB_THM:"):])
        elif s.startswith("PRIV_THM:"):
            private_list.append(s[len("PRIV_THM:"):])
        else:
            raise SystemExit(f"Unexpected Lean environment query output: {s}")

    if not expected_list or len(expected_list) != len(set(expected_list)):
        raise SystemExit(
            f"Unexpected public theorem extraction: total={len(expected_list)} unique={len(set(expected_list))}"
        )
    if len(private_list) != len(set(private_list)):
        raise SystemExit(
            f"Unexpected private theorem extraction: total={len(private_list)} unique={len(set(private_list))}"
        )
    required_priv = {
        "HollowMixedDisc.Witnesses.nat_add_assoc_pure",
        "HollowMixedDisc.Witnesses.nat_lt_add_succ",
    }
    private_set = set(private_list)
    missing_priv = sorted(required_priv - private_set)
    if missing_priv:
        raise SystemExit(f"Expected private helper theorems not audited: {missing_priv}")

    expected_set = set(expected_list)

    proc = subprocess.run(
        ["lake", "env", "lean", "VerifyAxioms.lean"],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        check=True,
        close_fds=True,
    )
    if proc.stderr.strip():
        raise SystemExit(f"Unexpected stderr from VerifyAxioms.lean:\n{proc.stderr}")
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]

    audited_list = []
    for ln in lines:
        m = re.fullmatch(r"'(.+)' does not depend on any axioms", ln)
        if not m:
            raise SystemExit(f"Unexpected axiom output line: {ln}")
        audited_list.append(m.group(1))

    if len(audited_list) != len(set(audited_list)):
        seen = set()
        dups = [t for t in audited_list if t in seen or seen.add(t)]
        raise SystemExit(f"Duplicate theorem(s) in VerifyAxioms.lean output: {dups}")

    audited_set = set(audited_list)
    missing = sorted(expected_set - audited_set)
    extra = sorted(audited_set - expected_set)
    if missing or extra:
        raise SystemExit(f"Axiom audit mismatch: missing={missing} extra={extra}")

    print(
        f"  VerifyAxioms.lean PASS: {len(audited_set)}/{len(expected_set)} public + "
        f"{len(private_set)}/{len(private_set)} private elaborated theorems verified (0 omitted, 0 duplicates, [] axioms).",
        flush=True,
    )

    if leanchecker_bin:
        print("[6/6] Running independent kernel replay via leanchecker --fresh...", flush=True)
        subprocess.run(
            ["lake", "env", leanchecker_bin, "--fresh", "HollowMixedDisc.Basic"],
            cwd=str(lean_dir),
            check=True,
            close_fds=True,
        )
        print("  leanchecker --fresh HollowMixedDisc.Basic PASS.", flush=True)
    elif allow_partial:
        print("[6/6] SKIPPED leanchecker (--allow-partial set; binary not found in PATH or ~/.local/bin).", flush=True)
        skipped_file.write_text(" leanchecker", encoding="utf-8")
    else:
        raise SystemExit("ERROR: leanchecker not found in PATH or ~/.local/bin (pass --allow-partial to skip Lean checks).")
finally:
    if lock_fd >= 0:
        os.close(lock_fd)
PY
    if [ -f "$TMPDIR/skipped_lean" ]; then
        SKIPPED_CHECKS="${SKIPPED_CHECKS}$(cat "$TMPDIR/skipped_lean")"
    fi
elif [ "$ALLOW_PARTIAL" -eq 1 ]; then
    echo "  SKIPPED Lean build, axiom audit, and leanchecker (--allow-partial set; lake not found in PATH)."
    SKIPPED_CHECKS="${SKIPPED_CHECKS} lake leanchecker"
else
    echo "ERROR: lake not found in PATH (pass --allow-partial to skip Lean checks)." >&2
    exit 1
fi

if [ -n "$SKIPPED_CHECKS" ]; then
    echo "PARTIAL CHECKS PASSED (skipped:$SKIPPED_CHECKS)."
elif [ "$ALLOW_PARTIAL" -eq 1 ]; then
    echo "PARTIAL-MODE RUN COMPLETED (0 tools skipped; run without --allow-partial for release gate)."
else
    echo "ALL CHECKS PASSED."
fi
