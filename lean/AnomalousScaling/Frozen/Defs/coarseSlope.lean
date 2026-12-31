module

public import AnomalousScaling.Frozen.existsUnique_coarseSlope

/-! # `coarseSlope` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The coarse slope `Σ_i`. -/
def coarseSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : Mat d :=
  Classical.choose (existsUnique_coarseSlope M hs i ω)

end

end AnomalousScaling
