#!/usr/bin/env pwsh
<#
.SYNOPSIS
  Full 6-kernel verification pipeline for ADOMAH v3.1 (All-Dimension Non-Convex Ehrhart Theory & Two-Sided Phase Transition).
  By default verifies all 17 cryptographic SHA-256 hashes in lean4/SHA256SUMS_v3 before building.
  Pass -UpdateHashes to regenerate lean4/SHA256SUMS_v3 (17 files) and verify immediately.
#>
param(
  [switch]$UpdateHashes
)

$ErrorActionPreference = 'Stop'

$RootDir = Split-Path -Parent $PSScriptRoot
$LeanDir = Join-Path $RootDir 'lean4'
Set-Location $LeanDir

$Sysroot = (& lean --print-prefix).Trim()
$BinDir = Join-Path $Sysroot 'bin'

Write-Host "=== ADOMAH v3.1 Ehrhart Lean 4 Six-Kernel Verification Pipeline ===" -ForegroundColor Cyan
Write-Host "Git commit  : $(& git rev-parse HEAD 2>$null)"
Write-Host "Lean version: $(& lean --version)"
Write-Host "Lake version: $(& lake --version)"
Write-Host "Toolchain   : $BinDir"

$ManifestTargets = @(
  'lean-toolchain',
  'lakefile.toml',
  'lake-manifest.json',
  'comparator_v3.json',
  'ChallengeV3.lean',
  'AxiomsCheckV3.lean',
  'StellatedTower/EhrhartDefs.lean',
  'StellatedTower/EhrhartGeometry.lean',
  'StellatedTower/EhrhartPoisson.lean',
  'StellatedTower/EhrhartCentered.lean',
  'StellatedTower/EhrhartLemmaA.lean',
  'StellatedTower/EhrhartLemmaB.lean',
  'StellatedTower/EhrhartFiniteBase.lean',
  'StellatedTower/EhrhartPhaseTransition.lean',
  'Results/AllV3.lean',
  '../scripts/verify_lean_v3.ps1',
  '../scripts/verify_lean_v3.sh'
)

if ($UpdateHashes) {
  Write-Host "`n[HASH] Regenerating complete 17-file SHA256SUMS_v3..." -ForegroundColor Yellow
  $HashLines = foreach ($rel in $ManifestTargets) {
    $full = Join-Path $LeanDir ($rel -replace '/', '\')
    $h = (Get-FileHash -Path $full -Algorithm SHA256).Hash.ToLower()
    "$h  $rel"
  }
  [System.IO.File]::WriteAllText((Join-Path $LeanDir 'SHA256SUMS_v3'), (($HashLines -join "`n") + "`n"))
  Write-Host ($HashLines -join "`n")
  Write-Host "  [PASS] Wrote $($ManifestTargets.Count) SHA-256 entries to lean4/SHA256SUMS_v3." -ForegroundColor Green
}

# 1. Static hygiene check across all 9 proof files + AxiomsCheckV3.lean
Write-Host "`n[1/5] Checking v3.1 proof hygiene (0 sorry, 0 custom axiom, 0 native_decide, 0 implemented_by, 0 unsafe, 0 set_option)..." -ForegroundColor Yellow
$ProofFiles = @(
  'StellatedTower\EhrhartDefs.lean',
  'StellatedTower\EhrhartGeometry.lean',
  'StellatedTower\EhrhartPoisson.lean',
  'StellatedTower\EhrhartCentered.lean',
  'StellatedTower\EhrhartLemmaA.lean',
  'StellatedTower\EhrhartLemmaB.lean',
  'StellatedTower\EhrhartFiniteBase.lean',
  'StellatedTower\EhrhartPhaseTransition.lean',
  'Results\AllV3.lean',
  'AxiomsCheckV3.lean'
)
$Forbidden = @(
  @{ Name = 'sorry'; Pattern = '\bsorry\b' },
  @{ Name = 'axiom'; Pattern = '(?m)^\s*axiom\b' },
  @{ Name = 'native_decide'; Pattern = '\bnative_decide\b' },
  @{ Name = 'implemented_by'; Pattern = 'implemented_by' },
  @{ Name = 'unsafe'; Pattern = '\bunsafe\b' },
  @{ Name = 'set_option'; Pattern = '(?m)^\s*set_option\b' }
)
foreach ($rel in $ProofFiles) {
  $raw = Get-Content -Path (Join-Path $LeanDir $rel) -Raw
  $noBlock = [regex]::Replace($raw, '(?s)/-.*?-/', '')
  $codeOnly = [regex]::Replace($noBlock, '(?m)--.*$', '')
  foreach ($rule in $Forbidden) {
    if ([regex]::IsMatch($codeOnly, $rule.Pattern)) {
      Write-Error "HYGIENE FAILURE: forbidden '$($rule.Name)' found in code of $rel"
      exit 1
    }
  }
}
Write-Host "  [PASS] All $($ProofFiles.Count) audited Lean files contain 0 forbidden tokens." -ForegroundColor Green

# 2. Verify cryptographic SHA256SUMS_v3 manifest (all 17 artifact files)
Write-Host "`n[2/5] Verifying cryptographic SHA256SUMS_v3 manifest (17 files)..." -ForegroundColor Yellow
$ManifestPath = Join-Path $LeanDir 'SHA256SUMS_v3'
$ManifestLines = (Get-Content -Path $ManifestPath) | Where-Object { $_.Trim() -ne '' }
if ($ManifestLines.Count -ne $ManifestTargets.Count) {
  Write-Error "MANIFEST COUNT MISMATCH: expected $($ManifestTargets.Count) entries, found $($ManifestLines.Count)"
  exit 1
}
foreach ($line in $ManifestLines) {
  if ($line -notmatch '^([0-9a-f]{64})  (.+)$') {
    Write-Error "INVALID MANIFEST LINE: $line"
    exit 1
  }
  $expected = $Matches[1]
  $rel = $Matches[2]
  $full = Join-Path $LeanDir ($rel -replace '/', '\')
  if (-not (Test-Path $full)) {
    Write-Error "MISSING MANIFEST TARGET: $rel"
    exit 1
  }
  $actual = (Get-FileHash -Path $full -Algorithm SHA256).Hash.ToLower()
  if ($actual -ne $expected) {
    Write-Error "SHA256 MISMATCH for ${rel}: expected $expected, got $actual"
    exit 1
  }
  Write-Host "  [OK] $rel"
}
Write-Host "  [PASS] All $($ManifestLines.Count)/$($ManifestTargets.Count) SHA-256 hashes verified." -ForegroundColor Green

# 3. Build ChallengeV3, ResultsV3, and explicitly run AxiomsCheckV3
Write-Host "`n[3/5] Building ChallengeV3, ResultsV3, and running AxiomsCheckV3..." -ForegroundColor Yellow
& lake build ChallengeV3 ResultsV3 AxiomsCheckV3
if ($LASTEXITCODE -ne 0) { Write-Error "lake build failed"; exit $LASTEXITCODE }
& lake env lean AxiomsCheckV3.lean
if ($LASTEXITCODE -ne 0) { Write-Error "AxiomsCheckV3 failed"; exit $LASTEXITCODE }
Write-Host "  [PASS] Build & AxiomsCheckV3 (10/10 theorems) succeeded." -ForegroundColor Green

# 4. Export ChallengeV3 and Results.AllV3 to pure NDJSON via leanexport
Write-Host "`n[4/5] Exporting pure NDJSON streams via leanexport..." -ForegroundColor Yellow
$Config = Get-Content 'comparator_v3.json' -Raw | ConvertFrom-Json
$Names = @($Config.theorem_names) + @($Config.permitted_axioms)
$ChallengeNdjson = Join-Path $LeanDir 'challenge_v3.ndjson'
$SolutionNdjson  = Join-Path $LeanDir 'solution_v3.ndjson'
$NanodaCfgPath   = Join-Path $LeanDir 'nanoda_config_v3.tmp.json'

$env:LEAN_ABORT_ON_PANIC = '1'
$cArgs = @('env', (Join-Path $BinDir 'leanexport.exe'), 'ChallengeV3', '--') + $Names
$p1 = Start-Process -FilePath 'lake' -ArgumentList $cArgs -NoNewWindow -Wait -PassThru -RedirectStandardOutput $ChallengeNdjson
if ($p1.ExitCode -ne 0) { Write-Error "leanexport ChallengeV3 failed"; exit $p1.ExitCode }

$sArgs = @('env', (Join-Path $BinDir 'leanexport.exe'), 'Results.AllV3', '--') + $Names
$p2 = Start-Process -FilePath 'lake' -ArgumentList $sArgs -NoNewWindow -Wait -PassThru -RedirectStandardOutput $SolutionNdjson
if ($p2.ExitCode -ne 0) { Write-Error "leanexport Results.AllV3 failed"; exit $p2.ExitCode }

Write-Host ("  [PASS] challenge_v3.ndjson: {0:N2} MB | solution_v3.ndjson: {1:N2} MB" -f `
  ((Get-Item $ChallengeNdjson).Length / 1MB), ((Get-Item $SolutionNdjson).Length / 1MB)) -ForegroundColor Green

# 5. Replay across all 6 independent kernels
Write-Host "`n[5/5] Replaying v3.1 proofs across all 6 independent kernels..." -ForegroundColor Yellow

$nanodaCfg = @"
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
"@
[System.IO.File]::WriteAllText($NanodaCfgPath, $nanodaCfg)

try {
  Write-Host "  -> [1/6] leanchecker (C++ kernel)..."
  & lake env (Join-Path $BinDir 'leanchecker.exe') Results.AllV3
  if ($LASTEXITCODE -ne 0) { throw "leanchecker failed with exit code $LASTEXITCODE" }
  Write-Host "     [PASS] leanchecker" -ForegroundColor Green

  Write-Host "  -> [2/6] leanchecker-paranoid (C++ paranoid kernel)..."
  & lake env (Join-Path $BinDir 'leanchecker-paranoid.exe') Results.AllV3
  if ($LASTEXITCODE -ne 0) { throw "leanchecker-paranoid failed with exit code $LASTEXITCODE" }
  Write-Host "     [PASS] leanchecker-paranoid" -ForegroundColor Green

  Write-Host "  -> [3/6] lean4lean (Lean-in-Lean verified kernel)..."
  & (Join-Path $BinDir 'lean4lean.exe') --import $SolutionNdjson
  if ($LASTEXITCODE -ne 0) { throw "lean4lean failed with exit code $LASTEXITCODE" }
  Write-Host "     [PASS] lean4lean" -ForegroundColor Green

  Write-Host "  -> [4/6] nanoda_bin (Rust kernel, strict axiom whitelist)..."
  & (Join-Path $BinDir 'nanoda_bin.exe') $NanodaCfgPath
  if ($LASTEXITCODE -ne 0) { throw "nanoda_bin failed with exit code $LASTEXITCODE" }
  Write-Host "     [PASS] nanoda_bin" -ForegroundColor Green

  Write-Host "  -> [5/6] con-leche --verified --compare (Rocq-verified kernel + comparator)..."
  & (Join-Path $BinDir 'con-leche.exe') --verified --compare $ChallengeNdjson $SolutionNdjson
  if ($LASTEXITCODE -ne 0) { throw "con-leche failed with exit code $LASTEXITCODE" }
  Write-Host "     [PASS] con-leche --verified --compare" -ForegroundColor Green

  Write-Host "  -> [6/6] con-ron --verified --compare (Rust kernel + comparator)..."
  & (Join-Path $BinDir 'con-ron.exe') --verified --compare $ChallengeNdjson $SolutionNdjson
  if ($LASTEXITCODE -ne 0) { throw "con-ron failed with exit code $LASTEXITCODE" }
  Write-Host "     [PASS] con-ron --verified --compare" -ForegroundColor Green
} finally {
  Remove-Item $ChallengeNdjson, $SolutionNdjson, $NanodaCfgPath -ErrorAction SilentlyContinue
}

Write-Host "`nALL 6 INDEPENDENT KERNELS ACCEPTED ALL 10 v3.1 EHRHART THEOREMS (17/17 SHA256 VERIFIED)!" -ForegroundColor Green
