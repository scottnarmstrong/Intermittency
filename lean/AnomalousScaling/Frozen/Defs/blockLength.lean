module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # `blockLength` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The block length `h = ⌈κ |log₃ γ|⌉`. -/
def blockLength (κ γ : ℝ) : ℤ := ⌈κ * |Real.logb 3 γ|⌉

end

end AnomalousScaling
