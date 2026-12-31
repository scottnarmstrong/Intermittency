module

import MatrixChaos.Provider.exists_gaussian_hasCov_isoTensor
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `exists_gaussian_hasCov_isoTensor`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- Lemma 2.2(i), second sentence: there is a centred Gaussian random matrix with covariance
`𝖢(σ_S², σ_Ω²)`. -/
theorem exists_gaussian_hasCov_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ HasGaussianLaw G P ∧ HasCov P G (isoTensor d σS2 σΩ2) :=
  by exact MatrixChaos.Provider.exists_gaussian_hasCov_isoTensor hd hS hΩ

end MatrixChaos
