#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PYTHON="${PYTHON:-python3}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-4}"
export PYTHONDONTWRITEBYTECODE=1

echo "=== STEP 1: COMPILE C++17/GMP SIEVE AND VERIFY FINITE CA CHAIN + SUPPORT BRIDGE ==="
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/scaled_robin_verify.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

GMP_FLAGS=()
if [ -f /opt/homebrew/include/gmp.h ]; then
    GMP_FLAGS=(-I/opt/homebrew/include -L/opt/homebrew/lib)
elif [ -f /usr/local/include/gmp.h ]; then
    GMP_FLAGS=(-I/usr/local/include -L/usr/local/lib)
fi

"${CXX:-c++}" -O3 -std=c++17 "$ROOT/verification/sieve_products.cpp" "${GMP_FLAGS[@]}" -lgmp -o "$TMP_DIR/sieve_products"
"$PYTHON" "$ROOT/verification/verify_finite_chain.py" "$TMP_DIR/sieve_products" "$ROOT/data/finite_chain/chain.json"

echo ""
echo "=== STEP 2: VERIFY ANALYTIC RH BOUND (C_rem = 5.44), 2,048 ZEROS, 1,262 CELLS & 5 NEGATIVE CONTROLS ==="
"$PYTHON" "$ROOT/verification/verify_analytic_rh.py" "$ROOT/data/witness.json"

echo ""
echo "=== ALL 384-BIT ARB FINITE + INFINITE VERIFICATIONS PASSED ==="
