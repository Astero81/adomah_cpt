#!/usr/bin/env bash
set -euo pipefail

# Full sandboxed (bwrap) multi-kernel verification pipeline for ADOMAH v2.0
# (Theorems 5-8, 11 declarations) — Linux / CI / MIT comparator standard.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR/lean4"

echo "=== ADOMAH v2.0 Lean 4 Sandboxed Multi-Kernel Verification ==="
lean --version

echo "[1/4] Checking proof hygiene (0 sorry, 0 custom axiom, 0 native_decide, 0 implemented_by)..."
python3 - <<'PY'
import pathlib, re, sys
bad = []
for root in ("StellatedTower", "ForMathlib", "Results"):
    for p in sorted(pathlib.Path(root).rglob("*.lean")):
        txt = p.read_text(encoding="utf-8")
        txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        txt = re.sub(r"--.*$", "", txt, flags=re.M)
        for name, pat in [("sorry", r"\bsorry\b"), ("axiom", r"^\s*axiom\b"),
                          ("native_decide", r"\bnative_decide\b"), ("implemented_by", r"implemented_by")]:
            if re.search(pat, txt, flags=re.M):
                bad.append((str(p), name))
if bad:
    print("HYGIENE FAILURE:", bad, file=sys.stderr)
    sys.exit(1)
print("  [PASS] All proof files contain 0 sorry, 0 custom axioms, 0 native_decide, 0 implemented_by.")
PY

echo "[2/4] Verifying cryptographic SHA256SUMS_v2 of contract files..."
sha256sum -c SHA256SUMS_v2

echo "[3/4] Fetching Mathlib cache and verifying AxiomsCheckV2..."
lake exe cache get
lake build ChallengeV2 ResultsV2 AxiomsCheckV2

echo "[4/4] Running sandboxed lake comparator --paranoid (all 6 independent kernels)..."
lake comparator --config comparator_v2.json --paranoid

echo "=== ALL V2.0 SANDBOXED MULTI-KERNEL CHECKS ACCEPTED ==="
