module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! Proof of the theorem `neZero_of_model`.

Adapted from `AnomalousScaling/Provider/neZero_of_model.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Provider

noncomputable section

variable {d : ℕ}

theorem neZero_of_model (M : ABKModel d) : NeZero d :=
  ⟨by have := M.shellPrefix.dimension; omega⟩

end

end AZCondensed.Provider
