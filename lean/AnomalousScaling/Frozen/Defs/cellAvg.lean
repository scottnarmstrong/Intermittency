module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `cellAvg` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `⨍_{y ∈ s} f`: the sum over the finite set `s` divided by its number of terms. -/
def cellAvg (s : Set (Fin d → ℤ)) (f : s → ℝ) : ℝ := (∑ᶠ y : s, f y) / Nat.card s

end

end AnomalousScaling
