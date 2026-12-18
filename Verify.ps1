param([switch]$InventoryOnly)
$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $rows = Import-Csv Sources.csv | Where-Object Module
    $modules = @(Get-Content PhysicsDegree.lean | ForEach-Object { $_ -replace '^import ', '' })
    if (Compare-Object @($rows.Module) $modules) { throw 'The chapter inventory and root imports differ.' }
    $sources = Get-ChildItem PhysicsDegree -File -Filter *.lean -Recurse
    if ($sources.Count -ne $modules.Count) { throw 'Unexpected number of chapter files.' }
    $names = foreach ($row in $rows) {
        $path = $row.Module.Replace('.', '/') + '.lean'
        $source = Get-Content -Raw -Encoding utf8 -LiteralPath $path
        if ($source -match '\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b') { throw "Review $path" }
        $ns = [regex]::Match($source, '(?m)^namespace ([\w.]+)').Groups[1].Value
        $localNames = @([regex]::Matches($source, '(?m)^theorem (\w+)') | ForEach-Object {
            $ns + '.' + $_.Groups[1].Value
        })
        if ($row.Theorem -cnotin $localNames) { throw "Missing primary result in $path" }
        $localNames
    }
    $targets = @(Get-Content Audit.lean | Where-Object { $_ -match '^#print axioms ' } |
        ForEach-Object { $_ -replace '^#print axioms ', '' })
    if (Compare-Object $names $targets -CaseSensitive) { throw 'Audit targets differ from theorems.' }
    Write-Output "Inventory checked for $($names.Count) theorems."; if ($InventoryOnly) { return }
    lake env lean --version
    if ($LASTEXITCODE) { throw "Lean toolchain unavailable." }
    lake build
    if ($LASTEXITCODE) { throw 'Build failed.' }
    $log = @(lake env lean Audit.lean)
    if ($LASTEXITCODE) { $log; throw 'Audit failed.' }
    $log | Set-Content -Encoding utf8 .lake/Audit.log
    $reports = @($log | Where-Object { $_ -match 'depends on axioms|does not depend on any axioms' })
    if ($reports.Count -ne $names.Count) { throw 'Incomplete axiom reports.' }
    foreach ($line in $reports) {
        if ($line -match 'does not depend on any axioms') { continue }
        if ($line -notmatch 'depends on axioms:\s*\[([^\]]*)\]') { throw $line }
        foreach ($item in $Matches[1].Split(',')) {
            if ($item.Trim() -cnotin 'propext','Quot.sound','Classical.choice') { throw $line }
        }
    }
    Write-Output "Checked $($rows.Count) modules and $($names.Count) theorems. See .lake/Audit.log."
} finally {
    Pop-Location
}
