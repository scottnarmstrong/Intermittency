module

import MatrixChaos.Provider.map_smul_exp_mul_exp_ne
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `map_smul_exp_mul_exp_ne`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:487-495`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 5.2, last sentence: for `β ≠ 0` and every number `c ≠ 0`, the law of
`c e^{β X₁} e^{β X₀}` differs from that of `e^{β (X₁ + X₀)}`. -/
theorem map_smul_exp_mul_exp_ne (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2) (hκ₀ : 0 < κ₀)
    (hG₀ : HasGaussianLaw X₀ P) (hG₁ : HasGaussianLaw X₁ P)
    (hc₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (hc₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (hind : IndepFun X₀ X₁ P) (hp₀ : ∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0)
    (hp₁ : ∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) {β : ℝ} (hβ : β ≠ 0) {c : ℝ}
    (hc : c ≠ 0) :
    P.map (fun ω => c • (NormedSpace.exp (β • X₁ ω) * NormedSpace.exp (β • X₀ ω))) ≠
      P.map (fun ω => NormedSpace.exp (β • (X₁ ω + X₀ ω))) :=
  by exact MatrixChaos.Provider.map_smul_exp_mul_exp_ne hd hS hκ₀ hG₀ hG₁ hc₀ hc₁ hind hp₀ hp₁ hβ hc

end MatrixChaos
