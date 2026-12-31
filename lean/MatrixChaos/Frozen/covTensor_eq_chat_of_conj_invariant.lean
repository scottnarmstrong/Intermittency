module

import MatrixChaos.Provider.covTensor_eq_chat_of_conj_invariant
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.covTensor
public import MatrixChaos.Frozen.Defs.IsCentredL2
public import MatrixChaos.Frozen.Defs.chat
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `covTensor_eq_chat_of_conj_invariant`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 2.2(iv), second sentence: if moreover `E[G²] = 0` and `E[|G e|²] = |e|²` for every
`e`, the covariance is `Ĉ`. -/
theorem covTensor_eq_chat_of_conj_invariant (hd : 2 ≤ d) (hG : IsCentredL2 P G)
    (htr : ∀ᵐ ω ∂P, (G ω).trace = 0)
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      covTensor P (fun ω => R * G ω * Rᵀ) = covTensor P G)
    (hsq : matrixIntegral P (fun ω => G ω * G ω) = 0)
    (hcol : ∀ e : Fin d → ℝ, ∫ ω, (G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e) ∂P = e ⬝ᵥ e) :
    covTensor P G = chat d :=
  by exact MatrixChaos.Provider.covTensor_eq_chat_of_conj_invariant hd hG htr hinv hsq hcol

end MatrixChaos
