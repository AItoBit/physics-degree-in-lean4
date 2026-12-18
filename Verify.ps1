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
    # Long qualified names can cause Lean to wrap the axiom list across lines.
    $pattern = "(?m)^'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\r?$"
    $reports = [regex]::Matches(($log -join [Environment]::NewLine), $pattern)
    $reportedNames = @($reports | ForEach-Object { $_.Groups[1].Value })
    if ($reports.Count -ne $names.Count -or (Compare-Object $names $reportedNames -CaseSensitive)) {
        throw 'Incomplete or inconsistent axiom reports.'
    }
    foreach ($report in $reports) {
        if (-not $report.Groups[2].Success) { continue }
        foreach ($item in $report.Groups[2].Value.Split(',')) {
            if ($item.Trim() -cnotin 'propext','Quot.sound','Classical.choice') { throw $report.Value }
        }
    }
    Write-Output "Checked $($rows.Count) modules and $($names.Count) theorems. See .lake/Audit.log."
} finally {
    Pop-Location
}
