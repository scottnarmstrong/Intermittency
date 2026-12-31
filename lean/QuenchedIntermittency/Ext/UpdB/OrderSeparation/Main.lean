module

public import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Inputs
public import Mathlib.Analysis.Convex.Function
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.terminalCoeff
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Law
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Profile
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Threshold
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Uniform

/-! # Theorem 3.19 from Steps 6 and 8(b)

`sections/12-order.tex:519-554` (Step 9 of the proof of Theorem 3.19). The conclusion below is that
of `order_of_separation`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- Theorem 3.19 (the order of separation) from the statements of Step 6 and of Step 8(b). -/
theorem order_of_separation_of_steps (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlow : LowerProfileInput d hd cstar hcstar)
    (hcrit : BelowCriticalInput d hd cstar hcstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
    have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
    ∃ (Λc Λt : ℝ) (hc : criticalCoeff cstar ρ hρ₀ = (Λc : EReal)),
      terminalCoeff cstar ρ hρ₀ ⟨Λc, hc⟩ = (Λt : EReal) ∧ 0 < Λc ∧ Λc < Λt ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ γε : ℝ, 0 < γε ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γε →
      let pm : ℝ := (1 - ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      let pp : ℝ := (1 + ε) * Λc * γ ^ (-(1 / 2 : ℝ))
      2 < pm ∧ pm < pp ∧ pp < γ ^ (-(3 / 4 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∃ ξf : ℝ → ℝ, ConvexOn ℝ (Set.Icc 2 (γ ^ (-(3 / 4 : ℝ)))) ξf ∧
        (∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-(3 / 4 : ℝ))), ∀ x : ℝ,
          IsInviscidExponent M p x ↔ x = ξf p) ∧
      (∃ μ, IsEnergyMeasure M 0 μ) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        (0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) ∨ HasPropertyAN M ∨
          ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let Qp : ℝ → EReal := fun p ↦ upperLogRate (fun k ↦
          ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
        let Qm : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
          ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
        let Am : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
          inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega))
        (∀ p : ℝ, 2 ≤ p → p ≤ pm → Qm p = ((ξf p : ℝ) : EReal) ∧ Qp p = ((ξf p : ℝ) : EReal)) ∧
        (∀ p : ℝ, pp < p → Qp p < Am p) ∧
        sInf {r : ℝ | 2 ≤ r ∧ Qp r < Am r} ∈ Set.Icc pm pp) ∧
      (∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 < η → ∃ γ' : ℝ, 0 < γ' ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ' →
      t * γ ^ (-(1 / 2 : ℝ)) ∈ Set.Icc (2 : ℝ) (γ ^ (-(3 / 4 : ℝ))) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
        (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
          ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
            Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
              Book.Ch02.vecNorm (matVecMul (matTranspose
                (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
        (∃ x : ℝ, IsInviscidExponent M (t * γ ^ (-(1 / 2 : ℝ))) x) ∧
        ∀ x : ℝ, IsInviscidExponent M (t * γ ^ (-(1 / 2 : ℝ))) x →
          |x - strainProfile cstar ρ hρ₀ t| ≤ η) := by
  have : NeZero d := ⟨by omega⟩
  intro ρ hρ hρ₀
  obtain ⟨Λc, Λt, hc, ht, hc₀, hct, -⟩ := strainProfile_critical_terminal cstar ρ hρ₀
  refine ⟨Λc, Λt, hc, ht, hc₀, hct, fun ε hε hε₁ ↦ ?_, fun t ht₀ η hη ↦ ?_⟩
  · obtain ⟨γε, hγε, H⟩ :=
      order_of_separation_uniform_of_steps d hd cstar hcstar hlow hcrit (strainProfile cstar ρ hρ₀)
        ε hε hε₁
    exact ⟨γε, hγε, H ρ hρ rfl Λc hc⟩
  · have hΥ := strainProfile_nonneg cstar ρ hρ₀ t
    obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = min (1 / 4) (η / (strainProfile cstar ρ hρ₀ t + 1)) := ⟨_, rfl⟩
    have hη₀ : 0 < η' := hη' ▸ lt_min (by norm_num) (by positivity)
    have hη₁ : η' < 1 / 2 := (hη'.trans_le (min_le_left _ _)).trans_lt (by norm_num)
    have hη₂ : η' * strainProfile cstar ρ hρ₀ t ≤ η := by
      have h := (le_div_iff₀ (by positivity)).1 (hη'.trans_le (min_le_right _ _))
      linarith only [h, hη₀]
    obtain ⟨γ₁, hγ₁, H₁⟩ := exponent_profile_bounds_of_lower_profile d hd cstar hcstar hlow t (2 * t)
      ht₀ (by linarith only [ht₀]) η' hη₀ hη₁
    obtain ⟨γ₂, hγ₂, H₂⟩ := orderSep_exponents d hd cstar hcstar
    have htm : t ∈ Set.Icc t (2 * t) := ⟨le_rfl, by linarith only [ht₀]⟩
    refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle ↦ ?_⟩
    obtain ⟨hmem, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _))
    refine ⟨hmem t htm, fun M hM hrot hzero ↦
      ⟨(H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot).1, ?_⟩⟩
    obtain ⟨hex, hx⟩ := H₁ ρ hρ₀ M hM hrot hzero t htm
    refine ⟨hex, fun x hxe ↦ abs_le.2 ?_⟩
    obtain ⟨h₁, h₂⟩ := hx x hxe
    constructor <;> linarith only [h₁, h₂, hη₂]

end QuenchedIntermittency
