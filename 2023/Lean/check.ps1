# Check the proof using a matching Mathlib build.
[CmdletBinding()]
param([string[]]$Modules, [string]$Cache)
$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$cached = if ($Cache) { (Resolve-Path -LiteralPath $Cache).Path } else { Join-Path $root '.lake\packages' }
if (-not (Test-Path -LiteralPath $cached -PathType Container)) {
    Push-Location -LiteralPath $root
    try {
        & lake exe cache get
        if ($LASTEXITCODE -ne 0) { throw "Could not retrieve the Mathlib cache." }
    } finally {
        Pop-Location
    }
}
$build = Join-Path $root 'build'
$deps = Get-ChildItem -LiteralPath $cached -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake\build\lib\lean'
}
if (-not $Modules) {
    $Modules = @('Ritangle2023.Problem', 'Ritangle2023.Witnesses', 'Ritangle2023.Bounds',
                 'Ritangle2023.Verify', 'Ritangle2023', 'Audit')
}
$previous = $env:LEAN_PATH
Push-Location -LiteralPath $root
try {
    $env:LEAN_PATH = (@($build) + $deps) -join ';'
    foreach ($name in $Modules) {
        $relative = $name.Replace('.', '\')
        $dest = Join-Path $build ($relative + '.olean')
        [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($dest))
        Write-Host "Checking $name"
        & lean -j 4 -o $dest ($relative + '.lean')
        if ($LASTEXITCODE -ne 0) { throw "Lean failed on $name" }
    }
} finally {
    Pop-Location
    $env:LEAN_PATH = $previous
}
