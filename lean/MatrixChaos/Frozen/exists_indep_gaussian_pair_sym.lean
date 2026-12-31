module

import MatrixChaos.Provider.exists_indep_gaussian_pair_sym
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `exists_indep_gaussian_pair_sym`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:487-495`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of Proposition 5.2 (not a statement of the paper): a pair as in Proposition 5.2
exists for all `σ_S² > 0` and `κ₀ > 0`. -/
theorem exists_indep_gaussian_pair_sym (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2)
    (hκ₀ : 0 < κ₀) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ HasGaussianLaw X₀ P ∧ HasGaussianLaw X₁ P ∧
      HasCov P X₀ (κ₀ • isoTensor d σS2 0) ∧ HasCov P X₁ (κ₀ • isoTensor d σS2 0) ∧
      IndepFun X₀ X₁ P ∧ (∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0) ∧
      (∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) :=
  by exact MatrixChaos.Provider.exists_indep_gaussian_pair_sym hd hS hκ₀

end MatrixChaos
