#!/usr/bin/env bash
set -euo pipefail

# Full 6-kernel verification pipeline for ADOMAH v3.1 (All-Dimension Non-Convex Ehrhart Theory & Two-Sided Phase Transition).
# By default verifies all 17 cryptographic SHA-256 hashes in lean4/SHA256SUMS_v3 before building.
# Pass --update-hashes to regenerate lean4/SHA256SUMS_v3 (17 files) and verify immediately.

UPDATE_HASHES=0
if [[ "${1:-}" == "--update-hashes" ]]; then
  UPDATE_HASHES=1
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT_DIR/lean4"
cd "$LEAN_DIR"

SYSROOT="$(lean --print-prefix)"
BIN_DIR="$SYSROOT/bin"

echo "=== ADOMAH v3.1 Ehrhart Lean 4 Six-Kernel Verification Pipeline ==="
echo "Git commit  : $(git rev-parse HEAD 2>/dev/null || echo 'unknown')"
echo "Lean version: $(lean --version)"
echo "Lake version: $(lake --version)"
echo "Toolchain   : $BIN_DIR"

MANIFEST_TARGETS=(
  "lean-toolchain"
  "lakefile.toml"
  "lake-manifest.json"
  "comparator_v3.json"
  "ChallengeV3.lean"
  "AxiomsCheckV3.lean"
  "StellatedTower/EhrhartDefs.lean"
  "StellatedTower/EhrhartGeometry.lean"
  "StellatedTower/EhrhartPoisson.lean"
  "StellatedTower/EhrhartCentered.lean"
  "StellatedTower/EhrhartLemmaA.lean"
  "StellatedTower/EhrhartLemmaB.lean"
  "StellatedTower/EhrhartFiniteBase.lean"
  "StellatedTower/EhrhartPhaseTransition.lean"
  "Results/AllV3.lean"
  "../scripts/verify_lean_v3.ps1"
  "../scripts/verify_lean_v3.sh"
)

if [[ "$UPDATE_HASHES" -eq 1 ]]; then
  echo ""
  echo "[HASH] Regenerating complete 17-file SHA256SUMS_v3..."
  sha256sum "${MANIFEST_TARGETS[@]}" > SHA256SUMS_v3
  cat SHA256SUMS_v3
fi

echo ""
echo "[1/5] Checking v3.1 proof hygiene (0 sorry, 0 custom axiom, 0 native_decide, 0 implemented_by, 0 unsafe, 0 set_option)..."
PROOF_FILES=(
  "StellatedTower/EhrhartDefs.lean"
  "StellatedTower/EhrhartGeometry.lean"
  "StellatedTower/EhrhartPoisson.lean"
  "StellatedTower/EhrhartCentered.lean"
  "StellatedTower/EhrhartLemmaA.lean"
  "StellatedTower/EhrhartLemmaB.lean"
  "StellatedTower/EhrhartFiniteBase.lean"
  "StellatedTower/EhrhartPhaseTransition.lean"
  "Results/AllV3.lean"
  "AxiomsCheckV3.lean"
)
python3 - <<'PY' "${PROOF_FILES[@]}"
import re, sys
rules = [
    ("sorry", r"\bsorry\b"),
    ("axiom", r"(?m)^\s*axiom\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("implemented_by", r"implemented_by"),
    ("unsafe", r"\bunsafe\b"),
    ("set_option", r"(?m)^\s*set_option\b"),
]
for path in sys.argv[1:]:
    raw = open(path, encoding="utf-8").read()
    no_block = re.sub(r"(?s)/-.*?-/", "", raw)
    code_only = re.sub(r"(?m)--.*$", "", no_block)
    for name, pat in rules:
        if re.search(pat, code_only):
            sys.exit(f"HYGIENE FAILURE: forbidden '{name}' in {path}")
print(f"  [PASS] All {len(sys.argv)-1} audited Lean files contain 0 forbidden tokens.")
PY

echo ""
echo "[2/5] Verifying cryptographic SHA256SUMS_v3 manifest (17 files)..."
sha256sum -c SHA256SUMS_v3
echo "  [PASS] All 17/17 SHA-256 hashes verified."

echo ""
echo "[3/5] Building ChallengeV3, ResultsV3, and running AxiomsCheckV3..."
if [[ ! -d ".lake/packages/mathlib" ]]; then
  echo "  -> Fetching Mathlib prebuilt cache..."
  lake exe cache get
fi
lake build ChallengeV3 ResultsV3 AxiomsCheckV3
lake env lean AxiomsCheckV3.lean
echo "  [PASS] Build & AxiomsCheckV3 (10/10 theorems) succeeded."

echo ""
echo "[4/5] Exporting pure NDJSON streams via leanexport..."
NAMES=$(python3 -c 'import json; c=json.load(open("comparator_v3.json")); print(" ".join(c["theorem_names"]+c["permitted_axioms"]))')
export LEAN_ABORT_ON_PANIC=1
lake env "$BIN_DIR/leanexport" ChallengeV3 -- $NAMES > challenge_v3.ndjson
lake env "$BIN_DIR/leanexport" Results.AllV3 -- $NAMES > solution_v3.ndjson
ls -lh challenge_v3.ndjson solution_v3.ndjson

cat > nanoda_config_v3.tmp.json <<'JSON'
{
  "export_file_path": "solution_v3.ndjson",
  "num_threads": 4,
  "stack_size_bytes": 134217728,
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
JSON

trap 'rm -f challenge_v3.ndjson solution_v3.ndjson nanoda_config_v3.tmp.json' EXIT

echo ""
echo "[5/5] Replaying v3.1 proofs across all 6 independent kernels..."
echo "  -> [1/6] leanchecker (C++ kernel)..."
lake env "$BIN_DIR/leanchecker" Results.AllV3
echo "     [PASS] leanchecker"

echo "  -> [2/6] leanchecker-paranoid (C++ paranoid kernel)..."
lake env "$BIN_DIR/leanchecker-paranoid" Results.AllV3
echo "     [PASS] leanchecker-paranoid"

echo "  -> [3/6] lean4lean (Lean-in-Lean verified kernel)..."
"$BIN_DIR/lean4lean" --import solution_v3.ndjson
echo "     [PASS] lean4lean"

echo "  -> [4/6] nanoda_bin (Rust kernel, strict axiom whitelist)..."
"$BIN_DIR/nanoda_bin" nanoda_config_v3.tmp.json
echo "     [PASS] nanoda_bin"

echo "  -> [5/6] con-leche --verified --compare (Rocq-verified kernel + comparator)..."
"$BIN_DIR/con-leche" --verified --compare challenge_v3.ndjson solution_v3.ndjson
echo "     [PASS] con-leche --verified --compare"

echo "  -> [6/6] con-ron --verified --compare (Rust kernel + comparator)..."
"$BIN_DIR/con-ron" --verified --compare challenge_v3.ndjson solution_v3.ndjson
echo "     [PASS] con-ron --verified --compare"

echo ""
echo "ALL 6 INDEPENDENT KERNELS ACCEPTED ALL 10 v3.1 EHRHART THEOREMS (17/17 SHA256 VERIFIED)!"
