module

public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.triadicE
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # `triadicM`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:441-449`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

variable (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- `M_N^disc(f) := ∫ f(x) E_N^disc(x) dx` (`01-statements.tex:448`). -/
noncomputable def triadicM (β : ℝ) (N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral volume (fun x => f x • triadicE P X β N ω x)

end MatrixChaos
