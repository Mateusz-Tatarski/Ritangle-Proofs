[CmdletBinding()]
param([string]$Module, [string]$Source, [string]$Cache)
$ErrorActionPreference = "Stop"
$root = $PSScriptRoot
$cached = if ($Cache) { (Resolve-Path -LiteralPath $Cache).Path } else { Join-Path $root '.lake\packages' }
Set-Location -LiteralPath $root
if (-not (Test-Path -LiteralPath $cached -PathType Container)) {
    & lake exe cache get
    if ($LASTEXITCODE -ne 0) { throw "Could not retrieve the Mathlib cache." }
}
$build = Join-Path $root 'build'
$dependencies = Get-ChildItem -LiteralPath $cached -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake\build\lib\lean'
}
$env:LEAN_PATH = (@($build) + $dependencies) -join ';'
$modules = if ($Module) { @($Module) } else {
    @('Problem', 'Constants', 'Arm', 'Graph', 'Separators', 'WideConstruction', 'Projection',
      'IntegralTable', 'Corner', 'CornerArea', 'SquareConstruction', 'ArcLength',
      'EndEstimates', 'Mixed', 'Cases', 'MixedPaths', 'EndPaths',
      'Phase', 'Index', 'Walks', 'BallWalks', 'LoopExtraction', 'DiscBoundary',
      'Excursions', 'Transverse', 'Crossing', 'ArcSeparation', 'FaceBoundary',
      'Cycles', 'Network', 'SpeedLength', 'EdgeArms', 'Reduction', 'InteriorCycle',
      'FaceIncidence', 'FaceLift', 'Obstruction', 'ArcLift', 'FaceLimit', 'ClassCount',
      'EulerBound', 'BaseFaces', 'FaceGrowth', 'JoinLift', 'EulerFormula', 'GraphCount',
      'Span', 'PlanarReduction', 'Degrees',
      'Isoperimetric', 'PathIntegral', 'CornerWulff', 'RelativeIso', 'Forest',
      'WallContact', 'TreeFaces', 'ForestPath', 'ChainCurves', 'WallPath',
      'TreeIntervals', 'TreeOrder', 'GreenSlice', 'GreenTurn', 'GreenDomain',
      'Green', 'Crosscut', 'FrameCCW', 'RouteAreas', 'OrderedArms',
      'WallEstimates', 'TreeEstimates', 'Connector', 'SpecialCases',
      'FourBounds', 'FourCorners', 'SquareRepeat', 'Tripod', 'MissingHorizontal',
      'TwoVertical', 'WideFour', 'GraphBounds') |
        ForEach-Object { 'Ritangle2020.' + $_ }
    'Ritangle2020'
    'Audit'
}
foreach ($name in $modules) {
    $relative = $name.Replace('.','\')
    $inputFile = if ($Source) { $Source } else { $relative + '.lean' }
    $dest = Join-Path $build ($relative + '.olean')
    [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($dest))
    Write-Host "Checking $name"
    & lean -j 3 -o $dest $inputFile
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
