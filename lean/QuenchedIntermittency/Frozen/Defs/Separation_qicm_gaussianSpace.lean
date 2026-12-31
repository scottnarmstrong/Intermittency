module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # `Separation.qicm_gaussianSpace`

Source: *Quenched intermittency*, `sections/08-separation.tex:43, sections/08-separation.tex:52`. -/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

namespace QuenchedIntermittency.Separation

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : T → Ω → ℝ}

/-- The Gaussian space of the process `g`: the closed linear span of its values in `L²(P)`. -/
@[expose] noncomputable def qicm_gaussianSpace (g : T → Ω → ℝ) (P : Measure Ω) :
    Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ {Z : Lp ℝ 2 P | ∃ t, (Z : Ω → ℝ) =ᵐ[P] g t}).topologicalClosure

end QuenchedIntermittency.Separation
