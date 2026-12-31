module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Common.Gaussian.Isotropy
import MatrixChaos.Tensor.Gaussian.LinearImage

/-! Proof of `MatrixChaos.identDistrib_transpose_of_hasCov_isoTensor`: `Gᵗ` is Gaussian with the
covariance of `G` (`sections/06-pf-brownian.tex:4`). -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

theorem identDistrib_transpose_of_hasCov_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (_hS : 0 ≤ σS2)
    (_hΩ : 0 ≤ σΩ2) (hG : HasGaussianLaw G P) (hcov : HasCov P G (isoTensor d σS2 σΩ2)) :
    IdentDistrib (fun ω => (G ω)ᵀ) G P P := by
  exact Gaussian.identDistrib_of_hasCov
    (Tensor.hasGaussianLaw_linearMap_matrix hG
      (transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toLinearMap)
    hG (hcov.transpose_isoTensor hd) hcov

end MatrixChaos.Provider
