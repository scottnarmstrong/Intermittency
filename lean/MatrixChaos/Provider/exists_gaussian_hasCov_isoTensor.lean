module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Common.Gaussian.Isotropy

/-! Proof of `MatrixChaos.exists_gaussian_hasCov_isoTensor`: the identity map under the centred
Gaussian measure on matrices (`sections/06-pf-brownian.tex:4`). -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem exists_gaussian_hasCov_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ HasGaussianLaw G P ∧ HasCov P G (isoTensor d σS2 σΩ2) :=
  have hT := Gaussian.isCovTensor_isoTensor hd hS hΩ
  ⟨_, inferInstance, Gaussian.gaussianMatrix (isoTensor d σS2 σΩ2), id, inferInstance,
    Gaussian.hasGaussianLaw_gaussianMatrix hT, Gaussian.hasCov_gaussianMatrix hT⟩

end MatrixChaos.Provider
