module

import AnomalousScaling.Provider.neZero_of_model
public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `neZero_of_model` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `d ≠ 0` for ABK's model (`d ≥ 2`); the solution operator needs it. -/
theorem neZero_of_model (M : ABKModel d) : NeZero d :=
  by exact AnomalousScaling.Provider.neZero_of_model M

end

end AnomalousScaling
