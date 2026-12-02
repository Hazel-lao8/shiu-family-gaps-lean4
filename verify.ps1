$ErrorActionPreference = 'Stop'

$projectRoot = Split-Path -Parent $MyInvocation.MyCommand.Path
$elanBin = Join-Path $env:USERPROFILE '.elan\bin'
$gitBin = Join-Path $env:ProgramFiles 'Git\cmd'
if (Test-Path -LiteralPath $elanBin) { $env:PATH = "$elanBin;$env:PATH" }
if (Test-Path -LiteralPath $gitBin) { $env:PATH = "$gitBin;$env:PATH" }

Push-Location $projectRoot
try {
    if (-not (Test-Path -LiteralPath 'logs')) {
        New-Item -ItemType Directory -Path 'logs' | Out-Null
    }

    & lake exe cache get *>&1 | Tee-Object -FilePath 'logs/cache.log'
    if ($LASTEXITCODE -ne 0) { throw "cache download failed: $LASTEXITCODE" }

    & lake build *>&1 | Tee-Object -FilePath 'logs/build.log'
    if ($LASTEXITCODE -ne 0) { throw "lake build failed: $LASTEXITCODE" }

    & lake env lean Erdos222/Audit.lean *>&1 | Tee-Object -FilePath 'logs/axioms.log'
    if ($LASTEXITCODE -ne 0) { throw "axiom audit failed: $LASTEXITCODE" }
}
finally {
    Pop-Location
}
