module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition

/-! # `sigmaBar` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `σ̄_l`, ABK's running diffusivity of the law of `a_l`. -/
def sigmaBar (M : ABKModel d) (l : ℤ) : ℝ := (Annealed.sigmaBar M l).1

end

end AnomalousScaling
