module

public import AnomalousScaling.Frozen.Defs.coarseSlope

/-! # `resampledSlope` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `Σ_i^{(k)}(ω, j') = Σ_i(ω with j_k replaced by j')`. -/
def resampledSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (k : ℤ) (ω : ℤ → ShellField d) (j' : ShellField d) : Mat d :=
  coarseSlope M hs i (Function.update ω k j')

end

end AnomalousScaling
