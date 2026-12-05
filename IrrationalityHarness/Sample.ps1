# Windows PowerShell 5.1; samples only, never runs Lean.
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$random = [System.Security.Cryptography.RandomNumberGenerator]::Create()
try {
    $byte = New-Object byte[] 1
    do { $random.GetBytes($byte) } while ($byte[0] -ge 252)
    $s = [int]$byte[0] % 36
} finally { $random.Dispose() }
$k = 1 + [int][Math]::Floor($s / 12)
$u = 1 + [int][Math]::Floor(($s % 12) / 4)
$v = $s % 4
$scale = 1
for ($i = 0; $i -lt $k; $i++) { $scale *= $k }
$witness = 2 * ($u + $v) - $scale
Write-Host "seed=$s k=$k u=$u v=$v witness=$witness"
if ($witness -lt 0) {
    Write-Host 'NEGATIVE_CANDIDATE: exact integer gate; independent Lean analytic gates still pending.'
    Write-Host "Lean witness term: (show UniformSeededArccos.witness ($s : Fin 36) < 0 from by decide)"
} else {
    Write-Host 'UNDETERMINED: nonnegative witness; no rationality conclusion.'
}
Write-Host 'SAMPLER_COMPLETE: no Lean execution.'
