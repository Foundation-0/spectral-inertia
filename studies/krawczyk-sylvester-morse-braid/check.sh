#!/usr/bin/env bash
set -euo pipefail

export CUDA_VISIBLE_DEVICES=""
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1

STUDY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

echo "[1/5] Checking Python AST for bare assert statements..."
python3 -I -B - "$STUDY_DIR/python/verify_krawczyk_morse.py" << 'PY'
import ast, sys
from pathlib import Path
src = Path(sys.argv[1]).read_text(encoding="utf-8")
tree = ast.parse(src, filename=sys.argv[1])
asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
if asserts:
    raise SystemExit(f"Bare assert statement(s) found at lines: {asserts}")
print("  0 bare assert statements.")
PY

echo "[2/5] Running exact-Q Python verifier in 3 isolated modes (-I -B, -I -O -B, -I -B -W error)..."
python3 -I -B "$STUDY_DIR/python/verify_krawczyk_morse.py" \
    --witness "$STUDY_DIR/witness_int128.txt" --json > "$TMPDIR/py_ib.json"
python3 -I -O -B "$STUDY_DIR/python/verify_krawczyk_morse.py" \
    --witness "$STUDY_DIR/witness_int128.txt" --json > "$TMPDIR/py_iob.json"
python3 -I -B -W error "$STUDY_DIR/python/verify_krawczyk_morse.py" \
    --witness "$STUDY_DIR/witness_int128.txt" --json > "$TMPDIR/py_werr.json"

cmp -s "$TMPDIR/py_ib.json" "$TMPDIR/py_iob.json"
cmp -s "$TMPDIR/py_ib.json" "$TMPDIR/py_werr.json"
cmp -s "$TMPDIR/py_ib.json" "$STUDY_DIR/certificate.json"
CERT_SHA="$(sha256sum "$STUDY_DIR/certificate.json" | awk '{print $1}')"
echo "  3-mode Python parity PASS (SHA-256: $CERT_SHA)"

echo "[3/5] Compiling and running strict C11 verifier (-O3 and ASan+UBSan)..."
CC="${CC:-cc}"
"$CC" -std=c11 -pedantic -Wall -Wextra -Werror -O3 \
    -o "$TMPDIR/ksm_o3" "$STUDY_DIR/src/krawczyk_sylvester_morse.c"
"$TMPDIR/ksm_o3" --witness "$STUDY_DIR/witness_int128.txt" --bench 20000000 \
    > "$TMPDIR/c_o3.json" 2> "$TMPDIR/c_o3.err"
cmp -s "$TMPDIR/py_ib.json" "$TMPDIR/c_o3.json"
cat "$TMPDIR/c_o3.err"

"$CC" -std=c11 -pedantic -Wall -Wextra -Werror -O1 -fsanitize=address,undefined \
    -o "$TMPDIR/ksm_asan" "$STUDY_DIR/src/krawczyk_sylvester_morse.c"
"$TMPDIR/ksm_asan" --witness "$STUDY_DIR/witness_int128.txt" --bench 2000000 \
    > "$TMPDIR/c_asan.json" 2> "$TMPDIR/c_asan.err"
cmp -s "$TMPDIR/py_ib.json" "$TMPDIR/c_asan.json"
cat "$TMPDIR/c_asan.err"
echo "  C11 -O3 and ASan+UBSan byte-identical to Python and certificate.json."

echo "[4/5] Verifying Lean 4 module (pure Init, zero axioms)..."
if command -v lake >/dev/null 2>&1; then
    (cd "$STUDY_DIR/lean" && lake build)
    python3 -I -B - "$STUDY_DIR/lean" << 'PY'
import re, subprocess, sys
from pathlib import Path
lean_dir = Path(sys.argv[1])
src = (lean_dir / "KrawczykSylvesterMorseCert.lean").read_text(encoding="utf-8")
no_comments = re.sub(r"/-.*?-/", "", re.sub(r"--[^\n]*", "", src), flags=re.S)
for bad in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bClassical\b"):
    if re.search(bad, no_comments):
        raise SystemExit(f"Forbidden token matched in Lean source: {bad}")
theorems, ns = [], []
for line in src.splitlines():
    m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line)
    if m_ns:
        ns.append(m_ns.group(1)); continue
    m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)", line)
    if m_end and ns:
        ns.pop(); continue
    m_thm = re.match(r"^\s*theorem\s+([A-Za-z0-9_']+)", line)
    if m_thm:
        theorems.append(".".join(ns + [m_thm.group(1)]))
snippet = "import KrawczykSylvesterMorseCert\n" + "\n".join(f"#print axioms {t}" for t in theorems) + "\n"
proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=str(lean_dir), input=snippet, capture_output=True, text=True, check=True)
lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
bad_ax = [ln for ln in lines if "does not depend on any axioms" not in ln]
if len(lines) != len(theorems) or bad_ax:
    raise SystemExit(f"Unexpected axioms: {bad_ax}")
print(f"  Lean #print axioms PASS: {len(theorems)}/{len(theorems)} public theorems depend on [].")
PY
    LEANCHECKER_BIN="${LEANCHECKER_BIN:-$(command -v leanchecker || true)}"
    if [ -z "$LEANCHECKER_BIN" ] && [ -x "$HOME/.local/bin/leanchecker" ]; then
        LEANCHECKER_BIN="$HOME/.local/bin/leanchecker"
    fi
    if [ -n "$LEANCHECKER_BIN" ]; then
        echo "[5/5] Running independent kernel replay via leanchecker --fresh..."
        LEAN_PATH="$STUDY_DIR/lean/.lake/build/lib/lean" "$LEANCHECKER_BIN" --fresh KrawczykSylvesterMorseCert
        echo "  leanchecker --fresh KrawczykSylvesterMorseCert PASS."
    else
        echo "[5/5] Skipping leanchecker (binary not found in PATH or ~/.local/bin)."
    fi
else
    echo "  Skipping Lean verification (lake not found in PATH)."
fi

echo "ALL CHECKS PASSED."
