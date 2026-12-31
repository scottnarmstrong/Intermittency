module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.Section3.Cutoff.Limit
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `coeffField` (Section 2.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The coefficient field of cutoff `m`, `a_m = ν I + k_m`, `k_m = ∑_{k ≤ m} j_k`, with
`k_m = 0` on the exceptional set (the complement of ABK's `LowerTailGood`). -/
def coeffField (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) : RegCoeffField d :=
  by classical exact if h : Cutoff.LowerTailGood ω then Cutoff.coefficientCutoff ν m ⟨ω, h⟩
  else RegCoeffField.constRegCoeffField (ν • (1 : Mat d))

end

end AZCondensed
