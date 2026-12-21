param(
  [ValidateRange(1,64)][int]$Threads = 2,
  [switch]$Fresh,
  [switch]$NoBuild
)
$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$beforePath = $env:LEAN_PATH
$beforeThreads = $env:LEAN_NUM_THREADS
$beforePanic = $env:LEAN_ABORT_ON_PANIC
Push-Location -LiteralPath $root
try {
  $env:LEAN_PATH = ''
  $env:LEAN_NUM_THREADS = "$Threads"
  $env:LEAN_ABORT_ON_PANIC = '1'
  $stamp = Get-Date -Format 'yyyyMMddHHmmssfff'
  $rec = Join-Path $root "record/run-$stamp"
  New-Item -ItemType Directory -Force -Path $rec | Out-Null
  Write-Output "Logs at $rec"
  function Invoke-FpwLakeStep([string]$Name, [string[]]$Options) {
    $dest = Join-Path $rec "$Name.log"
    Write-Output "lake $($Options -join ' ')"
    & lake @Options *> $dest
    $ec = $LASTEXITCODE
    if ($ec -ne 0) {
      Get-Content -LiteralPath $dest -Tail 45 | Write-Output
      throw "$Name failed (exit $ec)"
    }
    Get-Content -LiteralPath $dest -Tail 3 | Write-Output
    Write-Output "PASS $Name"
  }
  function Confirm-FpwCoverage([string]$Name, [string]$Prefix) {
    $want = @("FPW") + @(Get-ChildItem -LiteralPath 'FPW' -Filter '*.lean' -File | ForEach-Object { "FPW.$($_.BaseName)" })
    $got = @(Get-Content -LiteralPath (Join-Path $rec "$Name.log") | ForEach-Object {
      if ($_.StartsWith($Prefix)) { $_.Substring($Prefix.Length).Trim() }
    })
    if ($got.Count -ne $want.Count -or (Compare-Object -ReferenceObject $want -DifferenceObject $got -CaseSensitive)) {
      throw "Module list mismatch in $Name"
    }
    Write-Output "COVERAGE $Name $($want.Count)"
  }
  Invoke-FpwLakeStep 'toolchain' @('env','lean','--version')
  $flags = @('--no-ansi','--wfail')
  if ($NoBuild) { $flags += '--no-build' }
  Invoke-FpwLakeStep 'build' ($flags + @('build','FPW'))
  Invoke-FpwLakeStep 'trace' @('--no-ansi','--wfail','--no-build','build','FPW')
  Invoke-FpwLakeStep 'audit' @('env','lean','-DautoImplicit=false','-DwarningAsError=true','Audit.lean')
  Confirm-FpwCoverage 'audit' 'FPW_MODULE '
  if (-not (Select-String -LiteralPath (Join-Path $rec 'audit.log') -Pattern '^FPW_AXIOM_CHECK_PASS ' -Quiet)) {
    throw 'Missing axiom audit result'
  }
  Invoke-FpwLakeStep 'kernel' @('env','leanchecker','-v','FPW')
  Confirm-FpwCoverage 'kernel' 'replaying '
  if ($Fresh) { Invoke-FpwLakeStep 'fresh' @('env','leanchecker','--fresh','-v','FPW') }
  "FPW_VERIFICATION_PASS Fresh=$Fresh" | Set-Content -LiteralPath (Join-Path $rec 'PASS.txt') -Encoding ascii
  Write-Output "FPW_VERIFICATION_PASS Fresh=$Fresh"
} finally {
  $env:LEAN_PATH = $beforePath
  $env:LEAN_NUM_THREADS = $beforeThreads
  $env:LEAN_ABORT_ON_PANIC = $beforePanic
  Pop-Location
}
