module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Algsuperdiff.Section3.Cutoff.Limit

/-! # `cutoffSum` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The field `k_m = ∑_{k ≤ m} j_k`, `0` on the exceptional set (as in `coeffField`). -/
def cutoffSum (m : ℤ) (ω : ℤ → ShellField d) : Vec d → Mat d :=
  by classical exact if h : Cutoff.LowerTailGood ω then ⇑(Cutoff.cutoff m ⟨ω, h⟩) else 0

end

end AnomalousScaling
