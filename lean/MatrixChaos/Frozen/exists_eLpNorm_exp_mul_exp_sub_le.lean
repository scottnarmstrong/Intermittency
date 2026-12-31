module

import MatrixChaos.Provider.exists_eLpNorm_exp_mul_exp_sub_le
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-! # `exists_eLpNorm_exp_mul_exp_sub_le`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:487-495`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 5.2, (e.cmp.comm) first part: there is `C = C(d, κ₀, σ_S) < ∞` such that
`‖e^{β X₁} e^{β X₀} - e^{β (X₁ + X₀)} - (β²/2) [X₁, X₀]‖_{L²(P)} ≤ C |β|³` for `|β| ≤ 1`
(the norm of a matrix is `|·|_F`). -/
theorem exists_eLpNorm_exp_mul_exp_sub_le (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2)
    (hκ₀ : 0 < κ₀) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ),
      HasGaussianLaw X₀ P → HasGaussianLaw X₁ P →
      HasCov P X₀ (κ₀ • isoTensor d σS2 0) → HasCov P X₁ (κ₀ • isoTensor d σS2 0) →
      IndepFun X₀ X₁ P →
      (∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0) → (∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) →
      ∀ β : ℝ, |β| ≤ 1 →
        eLpNorm (fun ω => frobNorm (NormedSpace.exp (β • X₁ ω) * NormedSpace.exp (β • X₀ ω)
            - NormedSpace.exp (β • (X₁ ω + X₀ ω))
            - (β ^ 2 / 2) • (X₁ ω * X₀ ω - X₀ ω * X₁ ω))) 2 P ≤ ENNReal.ofReal (C * |β| ^ 3) :=
  by exact MatrixChaos.Provider.exists_eLpNorm_exp_mul_exp_sub_le hd hS hκ₀

end MatrixChaos
