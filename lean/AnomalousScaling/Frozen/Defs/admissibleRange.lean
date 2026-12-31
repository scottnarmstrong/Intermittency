module

public import AnomalousScaling.Frozen.Defs.blockLength

/-! # `admissibleRange` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The range `𝓡(c, γ₀)`: pairs `(γ, p)` with `0 < γ ≤ γ₀` and `2 ≤ p ≤ c (γh)^{-1/2}`. -/
def admissibleRange (κ c γ₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 ≤ γ₀ ∧ 2 ≤ q.2 ∧ q.2 ≤ c * (q.1 * blockLength κ q.1) ^ (-(1 / 2 : ℝ))}

end

end AnomalousScaling
