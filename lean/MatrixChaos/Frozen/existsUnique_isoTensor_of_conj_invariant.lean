module

import MatrixChaos.Provider.existsUnique_isoTensor_of_conj_invariant
public import MatrixChaos.Frozen.Defs.covTensor
public import MatrixChaos.Frozen.Defs.IsCentredL2
public import MatrixChaos.Frozen.Defs.isoTensor

/-! # `existsUnique_isoTensor_of_conj_invariant`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 2.2(iv), first sentence: a centred, square-integrable, almost surely trace-free random
matrix whose covariance is invariant under conjugation by `O(d)` has covariance
`𝖢(σ_S², σ_Ω²)` for exactly one pair `σ_S², σ_Ω² ≥ 0`. -/
theorem existsUnique_isoTensor_of_conj_invariant (hd : 2 ≤ d) (hG : IsCentredL2 P G)
    (htr : ∀ᵐ ω ∂P, (G ω).trace = 0)
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      covTensor P (fun ω => R * G ω * Rᵀ) = covTensor P G) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ covTensor P G = isoTensor d p.1 p.2 :=
  by exact MatrixChaos.Provider.existsUnique_isoTensor_of_conj_invariant hd hG htr hinv

end MatrixChaos
