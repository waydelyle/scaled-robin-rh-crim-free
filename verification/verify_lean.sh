#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. FORBIDDEN TOKEN SCAN ON ScaledRobin.lean ==="
python3 - <<'PY'
import pathlib, re, sys
src = pathlib.Path("ScaledRobin.lean").read_text(encoding="utf-8")
# Strip line/block comments? No, check the ENTIRE file (code + comments) for strictness.
forbidden = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "partial"]
hits = []
for tok in forbidden:
    if re.search(rf"\b{re.escape(tok)}\b", src):
        hits.append(tok)
if hits:
    print("FORBIDDEN TOKENS FOUND:", hits)
    sys.exit(1)
theorems = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", src, re.M)
lemmas = re.findall(r"^lemma\s+([A-Za-z0-9_']+)", src, re.M)
print(f"PASS forbidden scan: 0 hits across {len(src.splitlines())} lines")
print(f"Declarations found: {len(theorems)} theorems, {len(lemmas)} lemmas (total {len(theorems)+len(lemmas)})")
assert len(theorems) == 18, f"expected 18 theorems, got {len(theorems)}"
assert len(lemmas) == 12, f"expected 12 lemmas, got {len(lemmas)}"
PY

echo "=== 2. LAKE BUILD (Lean 4.36.0) ==="
lake --version
lake build ScaledRobin

echo "=== 3. LEANCHECKER KERNEL RE-VERIFICATION ==="
lake env leanchecker ScaledRobin
echo "PASS leanchecker ScaledRobin"

echo "=== 4. #print axioms ON ALL 18 THEOREMS + 12 AUXILIARY LEMMAS ==="
TMP_AX="$(mktemp "${TMPDIR:-/tmp}/scaled_robin_axioms.XXXXXX.lean")"
trap 'rm -f "$TMP_AX"' EXIT

{
  echo "import ScaledRobin"
  awk '/^(theorem|lemma) /{print "#print axioms ScaledRobin." $2}' ScaledRobin.lean
} > "$TMP_AX"

AX_OUT="$(lake env lean "$TMP_AX" 2>&1)"
printf '%s\n' "$AX_OUT"

python3 - "$AX_OUT" <<'PY'
import re, sys
out = sys.argv[1]
lines = [l.strip() for l in out.splitlines() if "depends on axioms:" in l]
assert len(lines) == 30, f"expected 30 axiom reports (18 theorems + 12 lemmas), got {len(lines)}"
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in lines:
    m = re.search(r"depends on axioms: \[(.*)\]$", line)
    assert m, f"unexpected line format: {line}"
    axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
    assert axioms <= allowed, f"disallowed axioms in: {line}"
print(f"PASS all {len(lines)} declarations depend strictly on {sorted(allowed)}")
PY

echo "=== LEAN 4 VERIFICATION COMPLETE ==="
