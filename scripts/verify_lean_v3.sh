#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT_DIR/lean4"
cd "$LEAN_DIR"

SYSROOT="$(lean --print-prefix)"
BIN_DIR="$SYSROOT/bin"

echo "=== ADOMAH v3.1 Ehrhart Lean 4 Six-Kernel Verification Pipeline ==="
echo "Lean version: $(lean --version)"
echo "Toolchain bin: $BIN_DIR"

echo ""
echo "[1/5] Checking v3.1 proof hygiene..."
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
)
python3 - <<'PY' "${PROOF_FILES[@]}"
import re, sys
rules = [
    ("sorry", r"\bsorry\b"),
    ("axiom", r"(?m)^\s*axiom\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("implemented_by", r"implemented_by"),
]
for path in sys.argv[1:]:
    raw = open(path, encoding="utf-8").read()
    no_block = re.sub(r"(?s)/-.*?-/", "", raw)
    code_only = re.sub(r"(?m)--.*$", "", no_block)
    for name, pat in rules:
        if re.search(pat, code_only):
            sys.exit(f"HYGIENE FAILURE: forbidden '{name}' in {path}")
print(f"  [PASS] All {len(sys.argv)-1} v3.1 proof files contain 0 sorry, 0 custom axioms, 0 native_decide.")
PY

echo ""
echo "[2/5] Building ChallengeV3, ResultsV3, and AxiomsCheckV3..."
lake build ChallengeV3 ResultsV3 AxiomsCheckV3

echo ""
echo "[3/5] Exporting pure NDJSON streams via leanexport..."
NAMES=$(python3 -c 'import json; c=json.load(open("comparator_v3.json")); print(" ".join(c["theorem_names"]+c["permitted_axioms"]))')
export LEAN_ABORT_ON_PANIC=1
lake env "$BIN_DIR/leanexport" ChallengeV3 -- $NAMES > challenge_v3.ndjson
lake env "$BIN_DIR/leanexport" Results.AllV3 -- $NAMES > solution_v3.ndjson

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
echo "[4/5] Replaying v3.1 proofs across all 6 independent kernels..."
lake env "$BIN_DIR/leanchecker" Results.AllV3
lake env "$BIN_DIR/leanchecker-paranoid" Results.AllV3
"$BIN_DIR/lean4lean" --import solution_v3.ndjson
"$BIN_DIR/nanoda_bin" nanoda_config_v3.tmp.json
"$BIN_DIR/con-leche" --verified --compare challenge_v3.ndjson solution_v3.ndjson
"$BIN_DIR/con-ron" --verified --compare challenge_v3.ndjson solution_v3.ndjson

echo ""
echo "[5/5] Writing SHA256SUMS_v3..."
sha256sum lean-toolchain lakefile.toml lake-manifest.json comparator_v3.json ChallengeV3.lean StellatedTower/EhrhartDefs.lean Results/AllV3.lean > SHA256SUMS_v3
cat SHA256SUMS_v3
echo ""
echo "ALL 6 INDEPENDENT KERNELS ACCEPTED ALL 10 v3.1 EHRHART THEOREMS!"
