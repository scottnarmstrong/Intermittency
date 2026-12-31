module

public import AnomalousScaling.Frozen.Defs.coarseSlope

/-! # `meanSlope` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `μ_b = d⁻¹ tr ⨍_i E Σ_i`. -/
def meanSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) : ℝ :=
  (d : ℝ)⁻¹ * Matrix.trace ((Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
    ∑ᶠ i : pairIndex d n L' L m, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)

end

end AnomalousScaling
