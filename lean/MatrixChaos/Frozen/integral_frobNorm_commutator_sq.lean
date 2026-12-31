module

import MatrixChaos.Provider.integral_frobNorm_commutator_sq
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `integral_frobNorm_commutator_sq`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:487-495`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 5.2, (e.cmp.comm) second part and the clause after it: `[X₁, X₀]` is
skew-symmetric and `E[|[X₁, X₀]|_F²] = 2 d³ κ₀² σ_S⁴ / ((d - 1)(d + 2))`. -/
theorem integral_frobNorm_commutator_sq (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2)
    (hκ₀ : 0 < κ₀) (hG₀ : HasGaussianLaw X₀ P) (hG₁ : HasGaussianLaw X₁ P)
    (hc₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (hc₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (hind : IndepFun X₀ X₁ P) (hp₀ : ∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0)
    (hp₁ : ∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) :
    (∀ ω, (X₁ ω * X₀ ω - X₀ ω * X₁ ω)ᵀ = -(X₁ ω * X₀ ω - X₀ ω * X₁ ω)) ∧
    Integrable (fun ω => frobNorm (X₁ ω * X₀ ω - X₀ ω * X₁ ω) ^ 2) P ∧
    ∫ ω, frobNorm (X₁ ω * X₀ ω - X₀ ω * X₁ ω) ^ 2 ∂P =
      2 * (d : ℝ) ^ 3 * κ₀ ^ 2 * σS2 ^ 2 / (((d : ℝ) - 1) * (d + 2)) :=
  by exact MatrixChaos.Provider.integral_frobNorm_commutator_sq hd hS hκ₀ hG₀ hG₁ hc₀ hc₁ hind hp₀ hp₁

end MatrixChaos
