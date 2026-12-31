module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # `blockLength` (Section 2.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The block length `h = ⌈(3/4)|log₃ γ|⌉` (Section 2.1). -/
def blockLength (γ : ℝ) : ℤ := ⌈(3 / 4 : ℝ) * |Real.logb 3 γ|⌉

end

end AZCondensed
