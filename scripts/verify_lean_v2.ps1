#!/usr/bin/env pwsh
<#
.SYNOPSIS
  Full 6-kernel verification pipeline for ADOMAH v2.0 (Theorems 5-8, 11 declarations)
  Lean 4 formal proof (Windows PowerShell 5.1 & 7+ compatible).

.DESCRIPTION
  1. Verifies zero `sorry`, custom `axiom`, `native_decide`, and `implemented_by`
     across all proof modules (`StellatedTower/`, `ForMathlib/`, `Results/`).
  2. Compiles `ChallengeV2`, `ResultsV2`, and `AxiomsCheckV2` (`lake build`).
  3. Exports pure NDJSON streams (`challenge_v2.ndjson`, `solution_v2.ndjson`) via
     `leanexport` (Lean v4.37.1, format 3.1.0).
  4. Replays and cross-compares all 11 v2.0 theorems through ALL SIX independent kernels:
       [1] leanchecker           (C++ official Lean 4 kernel)
       [2] leanchecker-paranoid  (C++ official paranoid kernel)
       [3] lean4lean             (Lean-in-Lean verified kernel, --import)
       [4] nanoda_bin            (Rust independent kernel, strict axiom whitelist)
       [5] con-leche             (Rocq-verified kernel, --verified --compare)
       [6] con-ron               (Rust kernel, --verified --compare)
  5. Writes cryptographic `lean4/SHA256SUMS_v2` for the v2.0 frozen contract files.
#>

$ErrorActionPreference = 'Stop'

$RootDir = Split-Path -Parent $PSScriptRoot
$LeanDir = Join-Path $RootDir 'lean4'
Set-Location $LeanDir

$Sysroot = (& lean --print-prefix).Trim()
$BinDir = Join-Path $Sysroot 'bin'

Write-Host "=== ADOMAH v2.0 Lean 4 Six-Kernel Verification Pipeline ===" -ForegroundColor Cyan
Write-Host "Lean version: $(& lean --version)"
Write-Host "Toolchain bin: $BinDir"

# 1. Static hygiene check (strip Lean comments first to avoid doc-comment false positives)
Write-Host "`n[1/5] Checking proof hygiene (0 sorry, 0 custom axiom, 0 native_decide, 0 implemented_by)..." -ForegroundColor Yellow
$ProofFiles = Get-ChildItem -Path 'StellatedTower','ForMathlib','Results' -Filter '*.lean' -Recurse
$Forbidden = @(
  @{ Name = 'sorry'; Pattern = '\bsorry\b' },
  @{ Name = 'axiom'; Pattern = '(?m)^\s*axiom\b' },
  @{ Name = 'native_decide'; Pattern = '\bnative_decide\b' },
  @{ Name = 'implemented_by'; Pattern = 'implemented_by' }
)
foreach ($f in $ProofFiles) {
  $raw = Get-Content -Path $f.FullName -Raw
  $noBlock = [regex]::Replace($raw, '(?s)/-.*?-/', '')
  $codeOnly = [regex]::Replace($noBlock, '(?m)--.*$', '')
  foreach ($rule in $Forbidden) {
    if ([regex]::IsMatch($codeOnly, $rule.Pattern)) {
      Write-Error "HYGIENE FAILURE: forbidden '$($rule.Name)' found in code of $($f.FullName)"
      exit 1
    }
  }
}
Write-Host "  [PASS] All $($ProofFiles.Count) proof files contain 0 sorry, 0 custom axioms, 0 native_decide, 0 implemented_by." -ForegroundColor Green

# 2. Build ChallengeV2, ResultsV2, and AxiomsCheckV2
Write-Host "`n[2/5] Building ChallengeV2, ResultsV2, and AxiomsCheckV2..." -ForegroundColor Yellow
& lake build ChallengeV2 ResultsV2 AxiomsCheckV2
if ($LASTEXITCODE -ne 0) { Write-Error "lake build failed"; exit $LASTEXITCODE }
Write-Host "  [PASS] Build & AxiomsCheckV2 succeeded." -ForegroundColor Green

# 3. Export ChallengeV2 and Results.AllV2 to pure NDJSON via leanexport
Write-Host "`n[3/5] Exporting pure NDJSON streams via leanexport..." -ForegroundColor Yellow
$Config = Get-Content 'comparator_v2.json' -Raw | ConvertFrom-Json
$Names = @($Config.theorem_names) + @($Config.permitted_axioms)
$ChallengeNdjson = Join-Path $LeanDir 'challenge_v2.ndjson'
$SolutionNdjson  = Join-Path $LeanDir 'solution_v2.ndjson'
$NanodaCfgPath   = Join-Path $LeanDir 'nanoda_config_v2.tmp.json'

$env:LEAN_ABORT_ON_PANIC = '1'
$cArgs = @('env', (Join-Path $BinDir 'leanexport.exe'), 'ChallengeV2', '--') + $Names
$p1 = Start-Process -FilePath 'lake' -ArgumentList $cArgs -NoNewWindow -Wait -PassThru -RedirectStandardOutput $ChallengeNdjson
if ($p1.ExitCode -ne 0) { Write-Error "leanexport ChallengeV2 failed"; exit $p1.ExitCode }

$sArgs = @('env', (Join-Path $BinDir 'leanexport.exe'), 'Results.AllV2', '--') + $Names
$p2 = Start-Process -FilePath 'lake' -ArgumentList $sArgs -NoNewWindow -Wait -PassThru -RedirectStandardOutput $SolutionNdjson
if ($p2.ExitCode -ne 0) { Write-Error "leanexport Results.AllV2 failed"; exit $p2.ExitCode }

Write-Host ("  [PASS] challenge_v2.ndjson: {0:N2} MB | solution_v2.ndjson: {1:N2} MB" -f `
  ((Get-Item $ChallengeNdjson).Length / 1MB), ((Get-Item $SolutionNdjson).Length / 1MB)) -ForegroundColor Green

# 4. Replay across all 6 independent kernels
Write-Host "`n[4/5] Replaying proofs across all 6 independent kernels..." -ForegroundColor Yellow

$nanodaCfg = @"
{
  "export_file_path": "solution_v2.ndjson",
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
  & lake env (Join-Path $BinDir 'leanchecker.exe') Results.AllV2
  if ($LASTEXITCODE -ne 0) { throw "leanchecker failed with exit code $LASTEXITCODE" }
  Write-Host "     [PASS] leanchecker" -ForegroundColor Green

  Write-Host "  -> [2/6] leanchecker-paranoid (C++ paranoid kernel)..."
  & lake env (Join-Path $BinDir 'leanchecker-paranoid.exe') Results.AllV2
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

# 5. Cryptographic SHA-256 manifest
Write-Host "`n[5/5] Writing SHA256SUMS_v2..." -ForegroundColor Yellow
$HashTargets = @('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'comparator_v2.json', 'ChallengeV2.lean', 'StellatedTower\Defs.lean', 'StellatedTower\DefsV2.lean', 'Results\AllV2.lean')
$HashLines = foreach ($rel in $HashTargets) {
  $h = (Get-FileHash -Path $rel -Algorithm SHA256).Hash.ToLower()
  "$h  $($rel -replace '\\','/')"
}
[System.IO.File]::WriteAllText((Join-Path $LeanDir 'SHA256SUMS_v2'), (($HashLines -join "`n") + "`n"))
Write-Host ($HashLines -join "`n")
Write-Host "`nALL 6 INDEPENDENT KERNELS ACCEPTED ALL 11 V2.0 THEOREMS!" -ForegroundColor Green
