module

import MatrixChaos.Provider.identDistrib_conj_of_hasCov_isoTensor
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `identDistrib_conj_of_hasCov_isoTensor`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 2.2(i), third sentence: `R G Rᵗ` has the law of `G` for every `R ∈ O(d)`. -/
theorem identDistrib_conj_of_hasCov_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hG : HasGaussianLaw G P) (hcov : HasCov P G (isoTensor d σS2 σΩ2))
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IdentDistrib (fun ω => R * G ω * Rᵀ) G P P :=
  by exact MatrixChaos.Provider.identDistrib_conj_of_hasCov_isoTensor hd hS hΩ hG hcov hR

end MatrixChaos
