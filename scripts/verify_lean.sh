#!/usr/bin/env bash
set -euo pipefail

# Full sandboxed (bwrap) multi-kernel verification pipeline (Linux / CI / MIT standard).

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR/lean4"

echo "=== ADOMAH Lean 4 Sandboxed Multi-Kernel Verification ==="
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

echo "[2/4] Verifying cryptographic SHA256SUMS of contract files..."
sha256sum -c SHA256SUMS

echo "[3/4] Fetching Mathlib cache and verifying AxiomsCheck..."
lake exe cache get
lake build Challenge Results AxiomsCheck

echo "[4/4] Running sandboxed lake comparator --paranoid (all 6 independent kernels)..."
lake comparator --config comparator.json --paranoid

echo "=== ALL SANDBOXED MULTI-KERNEL CHECKS ACCEPTED ==="
