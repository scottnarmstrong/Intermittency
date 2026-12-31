module

public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.zeroShell

/-! # `laggedDelta` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `Δ_k P_i = P_i − P_i^{[k]}`, with `P_i^{[k]}` computed with `j_k` replaced by `0`. -/
def laggedDelta (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (k : ℤ) (ω : ℤ → ShellField d) : Mat d :=
  laggedFactor M hs i ω - laggedFactor M hs i (Function.update ω k zeroShell)

end

end AnomalousScaling
