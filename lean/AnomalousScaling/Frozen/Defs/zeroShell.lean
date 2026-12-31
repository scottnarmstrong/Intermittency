module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `zeroShell` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The zero shell field. -/
def zeroShell : ShellField d :=
  ⟨0, fun _ ↦ hasFDerivAt_const _ _, fun _ ↦ hasFDerivAt_const _ _, fun _ _ _ ↦ by simp⟩

end

end AnomalousScaling
