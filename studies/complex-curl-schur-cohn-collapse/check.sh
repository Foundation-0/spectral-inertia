#!/usr/bin/env bash
set -euo pipefail

export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE=1

STUDY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

echo "[1/3] Lean 4 pure-Init build, axiom audit, and kernel check"
(
  cd "$STUDY_DIR/lean"
  lake build > "$TMPDIR/lake_build.log" 2>&1
)
cat "$TMPDIR/lake_build.log"

if grep -E '(^|[^a-zA-Z])warning:' "$TMPDIR/lake_build.log" >/dev/null 2>&1; then
  echo "FAIL: Lean build emitted warnings" >&2
  exit 1
fi
if grep -F 'depends on axioms:' "$TMPDIR/lake_build.log" >/dev/null 2>&1; then
  echo "FAIL: Lean theorem depended on at least one axiom" >&2
  exit 1
fi
AXIOM_FREE_COUNT="$(grep -cF 'does not depend on any axioms' "$TMPDIR/lake_build.log" || true)"
if [ "$AXIOM_FREE_COUNT" -lt 65 ]; then
  # On an incremental warm build Lake does not reprint info lines; re-check explicitly via lean.
  (
    cd "$STUDY_DIR/lean"
    lake env lean CurlSchur/Basic.lean > "$TMPDIR/lean_axioms.log" 2>&1
  )
  if grep -E '(^|[^a-zA-Z])warning:' "$TMPDIR/lean_axioms.log" >/dev/null 2>&1; then
    echo "FAIL: Lean check emitted warnings" >&2
    exit 1
  fi
  if grep -F 'depends on axioms:' "$TMPDIR/lean_axioms.log" >/dev/null 2>&1; then
    echo "FAIL: Lean theorem depended on at least one axiom" >&2
    exit 1
  fi
  AXIOM_FREE_COUNT="$(grep -cF 'does not depend on any axioms' "$TMPDIR/lean_axioms.log" || true)"
fi
if [ "$AXIOM_FREE_COUNT" -lt 65 ]; then
  echo "FAIL: expected >=65 axiom-free domain theorems, saw $AXIOM_FREE_COUNT" >&2
  exit 1
fi
echo "LEAN_AXIOM_FREE_THEOREMS=$AXIOM_FREE_COUNT"

LEANCHECKER_BIN="${LEANCHECKER:-}"
if [ -z "$LEANCHECKER_BIN" ]; then
  if command -v leanchecker >/dev/null 2>&1; then
    LEANCHECKER_BIN="$(command -v leanchecker)"
  elif [ -x "$HOME/.local/bin/leanchecker" ]; then
    LEANCHECKER_BIN="$HOME/.local/bin/leanchecker"
  fi
fi
if [ -n "$LEANCHECKER_BIN" ] && [ -x "$LEANCHECKER_BIN" ]; then
  (
    cd "$STUDY_DIR/lean"
    lake env "$LEANCHECKER_BIN" --fresh CurlSchur.Basic
  )
  echo "LEANCHECKER_FRESH=OK"
else
  echo "FAIL: leanchecker not found (install lean4checker or set LEANCHECKER)" >&2
  exit 1
fi

echo "[2/3] Exact Python verifier (3-mode parity + deterministic JSON + tamper check)"
python3 -I -B "$STUDY_DIR/python/verify_curl_schur.py" --emit-json "$TMPDIR/cert_regen.json" > "$TMPDIR/py_norm.out"
cmp "$STUDY_DIR/certificate.json" "$TMPDIR/cert_regen.json"
python3 -I -O -B "$STUDY_DIR/python/verify_curl_schur.py" --verify "$STUDY_DIR/certificate.json" > "$TMPDIR/py_opt.out"
python3 -I -B -W error "$STUDY_DIR/python/verify_curl_schur.py" --verify "$STUDY_DIR/certificate.json" > "$TMPDIR/py_werr.out"
cmp "$TMPDIR/py_norm.out" "$TMPDIR/py_opt.out"
cmp "$TMPDIR/py_norm.out" "$TMPDIR/py_werr.out"
cat "$TMPDIR/py_norm.out"

echo "[3/3] Independent strict C11 verifier (-O3 + ASan/UBSan + byte-identity + benchmark)"
CC_BIN="${CC:-gcc}"
"$CC_BIN" -std=c11 -O3 -Wall -Wextra -Werror -pedantic \
  "$STUDY_DIR/src/curl_schur_cert.c" -o "$TMPDIR/curl_schur_cert_o3"
"$CC_BIN" -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic \
  "$STUDY_DIR/src/curl_schur_cert.c" -o "$TMPDIR/curl_schur_cert_asan"

"$TMPDIR/curl_schur_cert_o3" "$STUDY_DIR/certificate.json" > "$TMPDIR/c_o3.out"
"$TMPDIR/curl_schur_cert_asan" "$STUDY_DIR/certificate.json" > "$TMPDIR/c_asan.out"
cmp "$TMPDIR/py_norm.out" "$TMPDIR/c_o3.out"
cmp "$TMPDIR/py_norm.out" "$TMPDIR/c_asan.out"

# Negative control: forge a Sylvester minor and recompute a valid payload_sha256.
python3 -I -B - "$STUDY_DIR/certificate.json" "$TMPDIR/cert_forged.json" << 'PY'
import hashlib
import json
import sys

with open(sys.argv[1], "r", encoding="utf-8") as fh:
    doc = json.load(fh)
doc["payload"]["module2_shear"]["pass_metric"]["sylvester_minors"][1] = "1/3"
canon = json.dumps(doc["payload"], sort_keys=True, separators=(",", ":")).encode("utf-8")
doc["payload_sha256"] = hashlib.sha256(canon).hexdigest()
with open(sys.argv[2], "w", encoding="utf-8", newline="\n") as fh:
    fh.write(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
PY
if python3 -I -B "$STUDY_DIR/python/verify_curl_schur.py" --verify "$TMPDIR/cert_forged.json" >/dev/null 2>&1; then
  echo "FAIL: Python verifier accepted forged Sylvester minor" >&2
  exit 1
fi
if "$TMPDIR/curl_schur_cert_asan" "$TMPDIR/cert_forged.json" >/dev/null 2>&1; then
  echo "FAIL: C11 verifier accepted forged Sylvester minor" >&2
  exit 1
fi

"$TMPDIR/curl_schur_cert_o3" --bench 2000 "$STUDY_DIR/certificate.json" > "$TMPDIR/c_bench.out"
cmp "$TMPDIR/py_norm.out" "$TMPDIR/c_bench.out"
echo "ALL_CHECKS_PASSED=OK"
