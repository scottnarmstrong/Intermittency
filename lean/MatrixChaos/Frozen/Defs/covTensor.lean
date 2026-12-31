module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib

/-! # `covTensor`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:10`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The second-moment tensor `T_{ijkl} = E[G_ij G_kl]` of a random matrix (`01-statements.tex:10`). -/
noncomputable def covTensor (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ) :
    Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun i j k l => ∫ ω, G ω i j * G ω k l ∂P

end MatrixChaos
