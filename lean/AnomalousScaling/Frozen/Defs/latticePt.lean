module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `latticePt` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The point `3^k z` of `3^k ℤ^d`. -/
def latticePt (k : ℤ) (z : Fin d → ℤ) : Vec d := (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)

end

end AnomalousScaling
