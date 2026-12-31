module

public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # `sepM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:342`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `M_t(f) := ∫ f(x) E_t(x) dx` (Definition 4.2, `01-statements.tex:341`), formed from a version
`E'`. -/
noncomputable def sepM (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral volume (fun x => f x • E' t ω x)

end MatrixChaos
