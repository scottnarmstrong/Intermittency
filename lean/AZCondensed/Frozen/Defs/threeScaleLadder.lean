module

public import AZCondensed.Frozen.Defs.ladderScale

/-! # `threeScaleLadder` (Section 8.1)

 The scale list m, m−h, then decrements of Jh while at least n+2+Jh, finally n+2. The paper takes k ≥ 3J, h ≥ 1 and g₀
 in the initial interval. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section


 /-- The scale list m, m−h, then decrements of Jh while at least n+2+Jh, finally n+2. The paper takes k ≥ 3J, h ≥ 1
and g₀ in the initial interval. -/
def threeScaleLadder (n g₀ h : ℤ) (J k : ℕ) : List ℤ :=
  let m := ladderScale g₀ h k
  [m, m - h] ++ (((List.range k).map (fun i : ℕ ↦ m - h - ((i : ℤ) + 1) * J * h)).filter
    (fun s ↦ decide (n + 2 + J * h ≤ s))) ++ [n + 2]

end

end AZCondensed
