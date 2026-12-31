module

import AnomalousScaling.Provider.fresh_field
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.Defs.freshC
public import AnomalousScaling.Frozen.Defs.sideCube
public import AnomalousScaling.Common.SubGaussian.Basic

/-! # `fresh_field` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

/-- AZ Theorem 3.7 (the fresh field). -/
theorem fresh_field (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (l : ℤ) (x : Vec d) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      (∀ (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D),
        Measurable[sigmaIoc M (l - g) l] (freshMatrix M x l g D hD) ∧
        Measure.map (fun ω ↦ -freshMatrix M x l g D hD ω) M.P.toMeasure =
          Measure.map (freshMatrix M x l g D hD) M.P.toMeasure ∧
        SubGaussian.psi2Norm (fun ω ↦ Book.Ch02.matrixOperatorNorm (freshMatrix M x l g D hD ω))
          M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * g))) ∧
      ∀ (y : Vec d) (s : ℝ), 0 < s → s ≤ (3 : ℝ) ^ (l - g) → sideCube y s ⊆ cube x (l - 2) →
      ∀ hQ : MeasurableSet (sideCube y s) ∧ sideCube y s ⊆ cube x l ∧ 0 < volume (sideCube y s),
        (∀ i₁ i₂ i₃ i₄ : Fin d, |∫ ω, freshMatrix M x l g _ hQ ω i₁ i₂ *
            freshMatrix M x l g _ hQ ω i₃ i₄ ∂M.P.toMeasure -
          tau M.nu γ cstar (l - g) g * freshC d i₁ i₂ i₃ i₄| ≤ C * γ) ∧
        ∀ ζ : Vec d, |∫ ω, Book.Ch02.vecNorm (matVecMul (matTranspose
            (1 + freshMatrix M x l g _ hQ ω)) ζ) ^ p ∂M.P.toMeasure -
          Real.exp (growthExponent d p * tau M.nu γ cstar (l - g) g) * Book.Ch02.vecNorm ζ ^ p| ≤
          C * p ^ 2 * γ * Book.Ch02.vecNorm ζ ^ p :=
  by exact AnomalousScaling.Provider.fresh_field d hd cstar hcstar κ hκ

end

end AnomalousScaling
