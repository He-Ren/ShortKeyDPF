[CmdletBinding()]
param(
    [string]$LeanHome = 'D:\DPFLeanEnv',
    [int]$Workers = 3
)
# Reuse a prepared Lean/mathlib installation, keeping build and caches on D.
$ErrorActionPreference = 'Stop'
$Root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
$Toolchain = Join-Path $LeanHome 'toolchain\bin\lean.exe'
$Mathlib = Join-Path $LeanHome 'mathlib'
if (-not (Test-Path -LiteralPath $Toolchain)) { throw "Cannot find $Toolchain" }
if (-not (Test-Path -LiteralPath "$Mathlib\.lake\build\lib\lean")) { throw 'Build mathlib v4.19.0 first' }
$Scratch = Join-Path $Root 'build\session'
if ([IO.Path]::GetPathRoot($Root) -ne 'D:\') { throw 'This launcher is for a checkout on D. See README for other platforms.' }
$settings = @{
    TEMP="$Scratch\tmp"; TMP="$Scratch\tmp"; TMPDIR="$Scratch\tmp"
    HOME="$Scratch\home"; USERPROFILE="$Scratch\home"; APPDATA="$Scratch\home\roaming"
    LOCALAPPDATA="$Scratch\home\local"; XDG_CACHE_HOME="$Scratch\cache"
    XDG_CONFIG_HOME="$Scratch\config"; XDG_DATA_HOME="$Scratch\data"
    TEXMFVAR="$Scratch\texmf-var"; TEXMFCONFIG="$Scratch\texmf-config"
    TEXMFCACHE="$Scratch\texcache"; TEXMFHOME="$Scratch\texmf"
    PYTHONDONTWRITEBYTECODE='1'; PYTHONUTF8='1'
}
$old = @{}
foreach ($name in $settings.Keys) {
    $old[$name] = [Environment]::GetEnvironmentVariable($name, 'Process')
}
Push-Location -LiteralPath $Root
try {
    foreach ($name in $settings.Keys) {
        $value = $settings[$name]
        if ($value.StartsWith($Scratch)) { $null = New-Item -ItemType Directory -Path $value -Force }
        [Environment]::SetEnvironmentVariable($name, $value, 'Process')
    }
    & python -B tools\experiments.py
    if ($LASTEXITCODE -ne 0) { throw 'Experiment failed' }
    & python -B tools\verify.py --lean $Toolchain --mathlib $Mathlib -j $Workers
    if ($LASTEXITCODE -ne 0) { throw 'Lean replay failed' }
    & python -B tools\paper.py
    if ($LASTEXITCODE -ne 0) { throw 'Paper compilation failed' }
} finally {
    foreach ($name in $settings.Keys) { [Environment]::SetEnvironmentVariable($name, $old[$name], 'Process') }
    Pop-Location
}
