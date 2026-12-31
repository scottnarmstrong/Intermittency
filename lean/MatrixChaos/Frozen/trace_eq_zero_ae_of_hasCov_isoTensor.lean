module

import MatrixChaos.Provider.trace_eq_zero_ae_of_hasCov_isoTensor
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `trace_eq_zero_ae_of_hasCov_isoTensor`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:36-59`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Lemma 2.2(i), third sentence: `tr G = 0` almost surely. -/
theorem trace_eq_zero_ae_of_hasCov_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hG : HasGaussianLaw G P) (hcov : HasCov P G (isoTensor d σS2 σΩ2)) :
    ∀ᵐ ω ∂P, (G ω).trace = 0 :=
  by exact MatrixChaos.Provider.trace_eq_zero_ae_of_hasCov_isoTensor hd hS hΩ hG hcov

end MatrixChaos
