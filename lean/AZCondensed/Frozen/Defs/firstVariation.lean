module

public import AZCondensed.Frozen.Defs.firstVariationIntegrand

/-! # `firstVariation` (Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The signed first variation M₁. -/
def firstVariation (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n) (p : ℝ)
    (m L c : ℤ) : ℝ :=
  ∫ ω, firstVariationIntegrand M n e' obs p m L c ω ∂M.P.toMeasure

end

end AZCondensed
