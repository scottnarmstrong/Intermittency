module

import MatrixChaos.Provider.exists_isCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise

/-! # `exists_isCompNoise`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:217-221`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of Definition 3.2 (not a statement of the paper): for `Q` as in Assumption 3.1 a
noise `W` as in Definition 3.2 exists. -/
theorem exists_isCompNoise (hd : 2 ≤ d)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ IsCompNoise P W Q :=
  by exact MatrixChaos.Provider.exists_isCompNoise hd hQ

end MatrixChaos
