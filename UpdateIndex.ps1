$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $audit = @('import PhysicsDegree', '', 'set_option pp.width 240', '')
    $index = foreach ($row in Import-Csv Sources.csv | Where-Object Module) {
        $path = $row.Module.Replace('.', '/') + '.lean'
        $source = Get-Content -Raw -Encoding utf8 -LiteralPath $path
        $ns = [regex]::Match($source, '(?m)^namespace ([\w.]+)').Groups[1].Value
        $results = @([regex]::Matches($source, '(?m)^theorem (\w+)') | ForEach-Object {
            $name = $_.Groups[1].Value
            $audit += "#check $ns.$name", "#print axioms $ns.$name"
            $name
        })
        [pscustomobject]@{
            Year=$row.Year
            Book=$row.Book
            Chapter=$row.Number
            Topic=$row.Title
            File=$path
            Theorems=$results.Count
            Coverage='Partial'
            Results=($results -join ' ')
        }
    }
    $audit | Set-Content -Encoding utf8 Audit.lean
    $index | Export-Csv -Encoding utf8 -NoTypeInformation Coverage.csv
} finally {
    Pop-Location
}
