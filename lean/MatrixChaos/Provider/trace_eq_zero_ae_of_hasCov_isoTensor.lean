module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Tensor.Gaussian.SecondMoments

/-! Proof of `MatrixChaos.trace_eq_zero_ae_of_hasCov_isoTensor`: `E[(tr G)²]` is a vanishing
contraction of `𝖢` (`sections/06-pf-brownian.tex:4`). -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

theorem trace_eq_zero_ae_of_hasCov_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (_hS : 0 ≤ σS2)
    (_hΩ : 0 ≤ σΩ2) (_hG : HasGaussianLaw G P) (hcov : HasCov P G (isoTensor d σS2 σΩ2)) :
    ∀ᵐ ω ∂P, (G ω).trace = 0 := by
  have _ : IsProbabilityMeasure P := inferInstance
  exact Tensor.trace_ae_eq_zero_of_hasCov_isoTensor hd hcov

end MatrixChaos.Provider
