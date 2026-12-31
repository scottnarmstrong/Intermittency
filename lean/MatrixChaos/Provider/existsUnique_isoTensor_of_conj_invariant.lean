module

public import MatrixChaos.Frozen.Defs.covTensor
public import MatrixChaos.Frozen.Defs.IsCentredL2
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import MatrixChaos.Tensor.Class.Classification

/-! Proof of `MatrixChaos.existsUnique_isoTensor_of_conj_invariant`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The two isotropic covariance parameters exist and are uniquely determined. -/
theorem existsUnique_isoTensor_of_conj_invariant (hd : 2 ≤ d) (hG : IsCentredL2 P G)
    (htr : ∀ᵐ ω ∂P, (G ω).trace = 0)
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      covTensor P (fun ω => R * G ω * Rᵀ) = covTensor P G) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ covTensor P G = isoTensor d p.1 p.2 := by
  obtain ⟨s, o, hs, ho, hT⟩ := Tensor.covTensor_exists_isoTensor hd hG htr hinv
  refine ⟨(s, o), ⟨hs, ho, hT⟩, ?_⟩
  rintro ⟨s', o'⟩ ⟨_, _, hT'⟩
  obtain ⟨hs', ho'⟩ := Tensor.isoTensor_parameters_eq hd (hT'.symm.trans hT)
  exact Prod.ext hs' ho'

end MatrixChaos.Provider
