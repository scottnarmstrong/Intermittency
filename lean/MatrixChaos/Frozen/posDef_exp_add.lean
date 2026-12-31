module

import MatrixChaos.Provider.posDef_exp_add
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `posDef_exp_add`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:487-495`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 5.2, last sentence: for `β ≠ 0`, `e^{β (X₁ + X₀)}` is symmetric and positive
definite. -/
theorem posDef_exp_add (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2) (hκ₀ : 0 < κ₀)
    (hG₀ : HasGaussianLaw X₀ P) (hG₁ : HasGaussianLaw X₁ P)
    (hc₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (hc₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (hind : IndepFun X₀ X₁ P) (hp₀ : ∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0)
    (hp₁ : ∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) {β : ℝ} (hβ : β ≠ 0) (ω : Ω) :
    (NormedSpace.exp (β • (X₁ ω + X₀ ω))).PosDef :=
  by exact MatrixChaos.Provider.posDef_exp_add hd hS hκ₀ hG₀ hG₁ hc₀ hc₁ hind hp₀ hp₁ hβ ω

end MatrixChaos
