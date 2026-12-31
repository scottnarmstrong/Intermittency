module

public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # `condSlope` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `X_i = E[Σ_i | 𝓕_{≤L'}]`, on the completed probability space. -/
def condSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) : (ℤ → ShellField d) → Mat d :=
  condExp (sigmaLE M L' Set.univ) M.P.toMeasure.completion (coarseSlope M hs i)

end

end AnomalousScaling
