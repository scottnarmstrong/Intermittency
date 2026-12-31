module

import MatrixChaos.Provider.ae_not_isSymm_exp_mul_exp
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `ae_not_isSymm_exp_mul_exp`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:487-495`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 5.2, last sentence: for `β ≠ 0`, `e^{β X₁} e^{β X₀}` is almost surely not
symmetric. -/
theorem ae_not_isSymm_exp_mul_exp (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2) (hκ₀ : 0 < κ₀)
    (hG₀ : HasGaussianLaw X₀ P) (hG₁ : HasGaussianLaw X₁ P)
    (hc₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (hc₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (hind : IndepFun X₀ X₁ P) (hp₀ : ∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0)
    (hp₁ : ∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) {β : ℝ} (hβ : β ≠ 0) :
    ∀ᵐ ω ∂P, ¬ (NormedSpace.exp (β • X₁ ω) * NormedSpace.exp (β • X₀ ω)).IsSymm :=
  by exact MatrixChaos.Provider.ae_not_isSymm_exp_mul_exp hd hS hκ₀ hG₀ hG₁ hc₀ hc₁ hind hp₀ hp₁ hβ

end MatrixChaos
