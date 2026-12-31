module

import LagrangianIntermittency.Provider.annealedExponent_growth_and_inviscid_floor
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.annealedExponent
public import LagrangianIntermittency.Frozen.Defs.cellGradientSum
public import LagrangianIntermittency.Frozen.Defs.inviscidAnnealedExponent

/-! # `annealedExponent_growth_and_inviscid_floor`

Source: *Lagrangian intermittency*, sections/01-statements.tex:330-344, sections/06-floor.tex:214-228. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

noncomputable section

/-- Proposition 3.16(b,c). A single calibration gives the growth bound for the viscous exponent
and the two regularity bounds and growth bound for the inviscid exponent. Integrability of the
underlying viscous and inviscid cell moments certifies the expectations. -/
theorem annealedExponent_growth_and_inviscid_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS γ₂ c C : ℝ,
      1 ≤ Creg ∧ 0 < γ₂ ∧ γ₂ ≤ γSS ∧ γSS ≤ 1 / 32 ∧ 0 < c ∧ 1 ≤ C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
      let Mγ : ℝ := (γ * (1 + |Real.log γ|) ^ 6)⁻¹
      let p₀ : ℝ := (Creg * γ * Real.log 3)⁻¹
      let A : ℝ → EReal := fun p ↦
        ((p - max (Creg * Real.sqrt γ * p) (Creg * Real.log 3 / 2 * γ * p ^ 2) : ℝ) : EReal)
      let B : EReal := (((2 * Creg * γ * Real.log 3)⁻¹ : ℝ) : EReal)
      let G : ℝ → EReal := fun p ↦
        ((c * Mγ * Real.log (p / Mγ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) : ℝ) : EReal)
      (∀ (p : ℝ), 0 < p → ∀ m n : ℤ, n + 2 ≤ m →
        Integrable (cellGradientSum M p m n ξ) M.P.toMeasure) ∧
      (γ ≤ γ₂ →
        (∀ n : ℤ, ∀ p : ℝ, C * Mγ ≤ p → G p ≤ annealedExponent M p n ξ) ∧
        (∀ p : ℝ, 0 < p → ∀ N : ℕ, 2 ≤ N →
          haveI := neZero_of_model M
          Integrable (fun ω ↦ cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
            ((3 : ℝ) ^ (-(N : ℤ)) * Book.Ch02.vecNorm
              (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ)) ^ p)
            M.P.toMeasure) ∧
        (∀ (p : ℝ) (hp : 0 < p), p < 2 / (Creg * γ * Real.log 3) →
          A p ≤ inviscidAnnealedExponent M hd p hp ξ hξ) ∧
        (∀ (p : ℝ) (hp : 0 < p), p₀ ≤ p →
          B ≤ inviscidAnnealedExponent M hd p hp ξ hξ) ∧
        (∀ (p : ℝ) (hp : 0 < p), C * Mγ ≤ p →
          G p ≤ inviscidAnnealedExponent M hd p hp ξ hξ)) :=
  by exact LagrangianIntermittency.Provider.annealedExponent_growth_and_inviscid_floor d hd cstar hcstar

end

end LagrangianIntermittency
