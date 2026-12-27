# Optional Windows build using a matching Mathlib cache.
[CmdletBinding()]
param(
    [string]$Cache
)
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
$previousThreads = $env:LEAN_NUM_THREADS
$overrides = $null
try {
    if (-not $previousThreads) { $env:LEAN_NUM_THREADS = '3' }
    $lakeOptions = @()
    if ($Cache) {
        $manifest = Get-Content -Raw -LiteralPath 'lake-manifest.json' | ConvertFrom-Json
        $packages = (Resolve-Path -LiteralPath $Cache).Path
        foreach ($pkg in $manifest.packages) {
            $dir = Join-Path $packages $pkg.name
            if (-not (Test-Path -LiteralPath (Join-Path $dir $pkg.configFile))) {
                throw "Cannot find the cached package $dir. See ../README.md for a standard Lake build."
            }
            $pkg.type = 'path'
            Add-Member -InputObject $pkg -NotePropertyName dir -NotePropertyValue $dir
        }
        $overrides = [IO.Path]::GetTempFileName()
        [IO.File]::WriteAllText($overrides, ($manifest | ConvertTo-Json -Depth 8))
        $lakeOptions = @("--packages=$overrides")
    } elseif (-not (Test-Path -LiteralPath '.lake\packages\mathlib' -PathType Container)) {
        & lake exe cache get
        if ($LASTEXITCODE -ne 0) { throw "Could not retrieve the Mathlib cache." }
    }
    & lake @lakeOptions --wfail build
    if ($LASTEXITCODE -ne 0) { throw "Lake build failed." }
    & lake @lakeOptions env lean -DwarningAsError=true Audit.lean
    if ($LASTEXITCODE -ne 0) { throw "Lean audit failed." }
} finally {
    if ($overrides) { Remove-Item -LiteralPath $overrides -Force }
    $env:LEAN_NUM_THREADS = $previousThreads
    Pop-Location
}
