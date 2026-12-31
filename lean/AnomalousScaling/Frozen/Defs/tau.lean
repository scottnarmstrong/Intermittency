module

public import AnomalousScaling.Frozen.Defs.molecularRatio

/-! # `tau` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `τ_l(g) = ½ log ((ϱ_l + 3^{2γg}) / (1 + ϱ_l))`. -/
def tau (ν γ cstar : ℝ) (l : ℤ) (g : ℕ) : ℝ :=
  1 / 2 * Real.log ((molecularRatio ν γ cstar l + (3 : ℝ) ^ (2 * γ * (g : ℝ))) /
    (1 + molecularRatio ν γ cstar l))

end

end AnomalousScaling
