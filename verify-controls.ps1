# SPDX-License-Identifier: MIT
[CmdletBinding()]
param(
    [Parameter(Mandatory)] [scriptblock] $RunLean,
    [Parameter(Mandatory)] [string] $OutputDirectory
)
$ErrorActionPreference = 'Stop'
$template = @'
import Mixed.Theorem
open Mixed
example (F : List (VertexSet @P@ 0 @Q@)) (h : F.Nodup)
    (hi : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = @RANK@)
    (hm : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) :
    F.length ≤ (vertexStar @RANK@ (.t3 (0 : Fin @P@)) : List (VertexSet @P@ 0 @Q@)).length :=
  graph_holroydTalbot (by decide) (by decide) (by decide) (by decide) F h hi hm 0
'@
foreach ($case in @(
    @{Name='RankOne'; P=1; Q=1; Rank=1; ShouldPass=$true},
    @{Name='OneShortCritical'; P=1; Q=2; Rank=2; ShouldPass=$true},
    @{Name='OneLongCritical'; P=4; Q=1; Rank=3; ShouldPass=$true},
    @{Name='OddCritical'; P=3; Q=4; Rank=4; ShouldPass=$true},
    @{Name='EvenCritical'; P=4; Q=2; Rank=3; ShouldPass=$true},
    @{Name='BeyondBound'; P=1; Q=2; Rank=5; ShouldPass=$false}
)) {
    $file = Join-Path $OutputDirectory ($case.Name + '.lean')
    $template.Replace('@P@', [string]$case.P).Replace('@Q@', [string]$case.Q).Replace('@RANK@', [string]$case.Rank) |
        Set-Content -LiteralPath $file -Encoding utf8NoBOM
    $result = & $RunLean $file
    $log = $result.Output + [Environment]::NewLine + $result.Error
    if ($case.ShouldPass) {
        if ($result.ExitCode -ne 0 -or $log -match '(?im)\bwarning:') {
            throw "Positive control $($case.Name) failed: $log"
        }
        Write-Output "Positive control accepted (p=$($case.P), q=$($case.Q), r=$($case.Rank))."
    } else {
        $errors = [regex]::Matches($log, '(?im)\berror:')
        if ($result.ExitCode -eq 0 -or $errors.Count -ne 1 -or $log -notmatch "decide[\s\S]*is false") {
            throw "Negative control did not reject exactly the false rank proof: $log"
        }
        Write-Output "Negative Lean control rejected (p=$($case.P), q=$($case.Q), r=$($case.Rank))."
    }
}

