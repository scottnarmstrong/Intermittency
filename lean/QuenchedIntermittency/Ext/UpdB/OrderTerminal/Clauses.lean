module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Inputs
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.terminalCoeff
import AnomalousScaling.TwoLevel.Window.Objects
import QuenchedIntermittency.Ext.Upd.Roughest.SecantRates
import QuenchedIntermittency.Ext.UpdB.LocalDim.LargeCell
import QuenchedIntermittency.Ext.UpdB.LocalDim.Pointwise
import QuenchedIntermittency.Ext.UpdB.LocalDim.SmallDim
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Law
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Profile
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Rates
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Threshold
import QuenchedIntermittency.Ext.UpdB.OrderSeparation.Uniform
import QuenchedIntermittency.Ext.UpdB.OrderTerminal.Parameters
import QuenchedIntermittency.Ext.UpdB.OrderTerminal.Realization
import QuenchedIntermittency.Ext.UpdB.Strain.Profile

/-! # The terminal order, the exponent `s(ξ)` and the least local dimension

`sections/12-order.tex:557-585` (Step A of the proof of Corollary 3.20), with a threshold uniform
over the laws of one profile, from the statements of Steps 6 and 8(b).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- The terminal coefficient depends on the law only through the profile. -/
private theorem terminalCoeff_congr {d : ℕ} [NeZero d] {cstar : ℝ}
    {ρ ρ' : ProbabilityMeasure (ShellField d)}
    {hρ : IsModelZeroShellLaw cstar ρ} {hρ' : IsModelZeroShellLaw cstar ρ'}
    (h : strainProfile cstar ρ hρ = strainProfile cstar ρ' hρ')
    (hc : ∃ c : ℝ, criticalCoeff cstar ρ hρ = (c : EReal))
    (hc' : ∃ c : ℝ, criticalCoeff cstar ρ' hρ' = (c : EReal)) :
    terminalCoeff cstar ρ hρ hc = terminalCoeff cstar ρ' hρ' hc' := by
  unfold terminalCoeff
  rw [criticalCoeff_congr h, h]

/-- Step A of the proof of Corollary 3.20 in the uniform form: for a profile function `Υ` and
`ε ∈ (0, 1/2)` one threshold serves every law of the shell with `strainProfile = Υ`. Almost surely,
for every slope with positive energy on `A_*`, the terminal order, `1 - s(ξ)` and the least local
dimension satisfy the bounds of Corollary 3.20(a). -/
theorem terminal_clauses_uniform_of_steps (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlow : LowerProfileInput d hd cstar hcstar)
    (hcrit : BelowCriticalInput d hd cstar hcstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (Υ : ℝ → ℝ) (ε : ℝ), 0 < ε → ε < 1 / 2 → ∃ γε : ℝ, 0 < γε ∧
    ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsShellLaw cstar ρ),
      have hρ₀ := isModelZeroShellLaw_of_isShellLaw hcstar hρ
      strainProfile cstar ρ hρ₀ = Υ → ∀ (Λc Λt : ℝ) (hc : criticalCoeff cstar ρ hρ₀ = (Λc : EReal)),
      terminalCoeff cstar ρ hρ₀ ⟨Λc, hc⟩ = (Λt : EReal) →
      ∀ γ : ℝ, 0 < γ → γ ≤ γε →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = ρ →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
        0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let θ : ℝ := deriv Υ Λc * Real.sqrt γ
        let Am : ℝ → EReal := fun p ↦ lowerLogRate (fun k ↦
          inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega))
        let s : EReal := roughestExponent ξ hξ ω
        let dmin : EReal :=
          ⨅ x ∈ cube (0 : Vec d) (-2), MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x
        sInf {r : ℝ | 2 ≤ r ∧ (r : EReal) * (1 - s) < Am r} ∈
          Set.Icc ((1 - ε) * Λt * γ ^ (-(1 / 2 : ℝ))) ((1 + ε) * Λt * γ ^ (-(1 / 2 : ℝ))) ∧
        (((1 - ε) * θ : ℝ) : EReal) ≤ 1 - s ∧ 1 - s ≤ (((1 + ε) * θ : ℝ) : EReal) ∧
        ((2 * (1 - ε) * θ : ℝ) : EReal) ≤ (((d : ℝ) + γ : ℝ) : EReal) - dmin ∧
        (((d : ℝ) + γ : ℝ) : EReal) - dmin ≤ ((2 * (1 + ε) * θ : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  intro Υ ε hε hε₁
  by_cases hex : ∃ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ),
      strainProfile cstar ρ hρ = Υ
  swap
  · exact ⟨1, one_pos, fun ρ hρ hΥ ↦ (hex ⟨ρ, _, hΥ⟩).elim⟩
  obtain ⟨ρ₁, hρ₁, hΥ₁⟩ := hex
  -- Step A1: the parameters
  obtain ⟨Λ, Λ', hΛ, hΛ', hΛ₀, hΛΛ', hid, hδ, -, hbelow, -, habove⟩ :=
    strainProfile_critical_terminal cstar ρ₁ hρ₁
  obtain ⟨-, -, -, hsm, -, -⟩ := strainProfile_analytic_properties cstar ρ₁ hρ₁
  have hΥ₀ := strainProfile_nonneg cstar ρ₁ hρ₁ Λ
  rw [hΥ₁] at hid hδ hbelow habove hsm hΥ₀
  have hΛ'₀ : 0 < Λ' := hΛ₀.trans hΛΛ'
  have hεΛ : 0 < ε * Λ' := mul_pos hε hΛ'₀
  obtain ⟨tm, htm⟩ : ∃ t : ℝ, t = (1 - ε) * Λ' := ⟨_, rfl⟩
  obtain ⟨tp, htp⟩ : ∃ t : ℝ, t = (1 + ε) * Λ' := ⟨_, rfl⟩
  have htm₀ : 0 < tm := htm ▸ mul_pos (by linarith only [hε₁]) hΛ'₀
  have htp' : Λ' < tp := by linarith only [htp, hεΛ]
  obtain ⟨η₁, η₂, a, b, hη₁, hη₁ε, hm, hp, hη₂, hη₂₁, ha, hab, hbΛ, hsec⟩ :=
    exists_terminal_parameters (Λm := Λ / 2) (half_lt_self hΛ₀)
      ((hsm.differentiable (by simp)) Λ).hasDerivAt hδ hε
      (hbelow tm htm₀ (by linarith only [htm, hεΛ])) (habove tp htp')
  have ha₀ : 0 < a := (half_pos hΛ₀).trans_le ha
  have hbp : b < tp := hbΛ.trans (hΛΛ'.trans htp')
  have hmp : tm < tp := by linarith only [htm, htp, hεΛ]
  obtain ⟨γ₁, hγ₁, H₁⟩ := exponent_profile_bounds_of_lower_profile d hd cstar hcstar hlow
    (min a tm) tp (lt_min ha₀ htm₀) ((min_le_right _ _).trans_lt hmp) η₂ hη₂
    ((hη₂₁.trans hη₁ε).trans_lt hε₁)
  obtain ⟨γ₂, hγ₂, H₂⟩ := hcrit Υ b (ha₀.trans hab)
  obtain ⟨γ₃, hγ₃, H₃⟩ := orderSep_exponents d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H₄⟩ := qidim_localDim_pointwise d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, H₅⟩ := qidim_exists_small_dim_of_max_rate d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), by positivity, ?_⟩
  intro ρ hρ hρ₀ hΥ Λc Λt hΛc hΛt γ hγ hle M hM hrot hzero μ hμ
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄, hle₅⟩ := hle
  have hΥ' := hΥ.trans hΥ₁.symm
  obtain rfl : Λc = Λ := EReal.coe_injective (hΛc.symm.trans ((criticalCoeff_congr hΥ').trans hΛ))
  obtain rfl : Λt = Λ' :=
    EReal.coe_injective (hΛt.symm.trans ((terminalCoeff_congr hΥ' _ ⟨_, hΛ⟩).trans hΛ'))
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = γ ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hc : 0 < c := hcdef ▸ Real.rpow_pos_of_pos hγ _
  have hroot : Real.sqrt γ = c⁻¹ := by rw [hcdef, Real.rpow_neg hγ.le, inv_inv, Real.sqrt_eq_rpow]
  -- the exponents
  obtain ⟨-, ξf, -, hξ, hmono, -, hup⟩ := H₃ γ hγ hle₃ M hM hrot
  obtain ⟨hmem, H₁⟩ := H₁ γ hγ hle₁
  have H₁ := H₁ ρ hρ₀ M hM hrot hzero
  rw [hΥ, ← hcdef] at H₁
  rw [← hcdef] at hmem
  have hprof (t : ℝ) (ht : t ∈ Set.Icc (min a tm) tp) :
      (1 - η₂) * Υ t ≤ ξf (t * c) ∧ ξf (t * c) ≤ (1 + η₂) * Υ t :=
    (H₁ t ht).2 _ ((hξ _ (hmem t ht) _).2 rfl)
  have haI : a ∈ Set.Icc (min a tm) tp := ⟨min_le_left _ _, (hab.trans hbp).le⟩
  have hbI : b ∈ Set.Icc (min a tm) tp := ⟨(min_le_left _ _).trans hab.le, hbp.le⟩
  have hΛI : Λc ∈ Set.Icc (min a tm) tp := ⟨hbI.1.trans hbΛ.le, (hΛΛ'.trans htp').le⟩
  have htmI : tm ∈ Set.Icc (min a tm) tp := ⟨min_le_right _ _, hmp.le⟩
  have htpI : tp ∈ Set.Icc (min a tm) tp := ⟨htmI.1.trans hmp.le, le_rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (ξf (b * c) - ξf (a * c)) / (b * c - a * c) := ⟨_, rfl⟩
  have hβθ : (1 - η₁) * (deriv Υ Λc * c⁻¹) ≤ β := by
    have h := mul_le_mul_of_nonneg_right (hsec _ _ (hprof b hbI).1 (hprof a haI).2) (inv_pos.2 hc).le
    rwa [mul_assoc, ← div_eq_mul_inv (_ / _), div_div, sub_mul b a c, ← hβ] at h
  have hθ : 0 < deriv Υ Λc * c⁻¹ := mul_pos hδ (inv_pos.2 hc)
  have hlo : (1 - ε) * (deriv Υ Λc * c⁻¹) ≤ (1 - η₁) * (deriv Υ Λc * c⁻¹) :=
    mul_le_mul_of_nonneg_right (by linarith only [hη₁ε]) hθ.le
  have hhi : (1 + η₁) * (deriv Υ Λc * c⁻¹) ≤ (1 + ε) * (deriv Υ Λc * c⁻¹) :=
    mul_le_mul_of_nonneg_right (by linarith only [hη₁ε]) hθ.le
  have hleg : (ξf (Λc * c) + d) / (Λc * c) ≤ (1 + η₁) * (deriv Υ Λc * c⁻¹) := by
    rw [div_le_iff₀ (mul_pos hΛ₀ hc)]
    have h₁ := (hprof Λc hΛI).2.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hη₂₁] : 1 + η₂ ≤ 1 + η₁) hΥ₀)
    have h₂ : (1 + η₁) * (deriv Υ Λc * c⁻¹) * (Λc * c) = (1 + η₁) * (Υ Λc + d) := by
      rw [hid]
      field_simp
    rw [h₂]
    linarith only [h₁, mul_nonneg hη₁.le (Nat.cast_nonneg (α := ℝ) d)]
  have hdiv (t : ℝ) (x : ℝ) : x / (t * c) = x / t * c⁻¹ := by rw [← div_div, div_eq_mul_inv]
  have hrm : ξf (tm * c) / (tm * c) ≤ (1 - η₁) * (deriv Υ Λc * c⁻¹) := by
    rw [hdiv, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hm.le) (inv_pos.2 hc).le
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((hprof tm htmI).2.trans ?_) htm₀.le
    exact mul_le_mul_of_nonneg_right (by linarith only [hη₂₁])
      (hΥ₁ ▸ strainProfile_nonneg cstar ρ₁ hρ₁ tm)
  have hrp : (1 + η₁) * (deriv Υ Λc * c⁻¹) < ξf (tp * c) / (tp * c) := by
    rw [hdiv, ← mul_assoc]
    refine mul_lt_mul_of_pos_right (hp.trans_le ?_) (inv_pos.2 hc)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right (le_trans ?_ (hprof tp htpI).1) (htm₀.trans hmp).le
    exact mul_le_mul_of_nonneg_right (by linarith only [hη₂₁])
      (hΥ₁ ▸ strainProfile_nonneg cstar ρ₁ hρ₁ tp)
  -- the events
  obtain ⟨-, H₂⟩ := H₂ ρ hρ hΥ (hΛc ▸ EReal.coe_lt_coe_iff.2 hbΛ) γ hγ hle₂
  obtain ⟨-, ξg, _, hξg, -, -, H₂⟩ := H₂ M hM hrot hzero
  rw [← hcdef] at hξg H₂
  have hac : a * c ∈ Set.Icc 2 (b * c) := ⟨(hmem a haI).1, mul_le_mul_of_nonneg_right hab.le hc.le⟩
  have hbc : b * c ∈ Set.Icc 2 (b * c) := ⟨(hmem b hbI).1, le_rfl⟩
  have hfg {p : ℝ} (hp : p ∈ Set.Icc 2 (b * c)) : ξg p = ξf p :=
    ((hξg p hp _).1 ((hξ p ⟨hp.1, hp.2.trans (hmem b hbI).2⟩ _).2 rfl)).symm
  have hzero' : latticePt (-2) (0 : Fin d → ℤ) = (0 : Vec d) := TwoLevel.latticePt_zero _
  filter_upwards [hup, (H₂ μ hμ).2, H₄ γ hγ hle₄ M hM hrot μ hμ, H₅ γ hγ hle₅ M hM hrot μ hμ]
    with ω hω₁ hω₂ hω₄ hω₅ ξ hξ₁ hpos e' he' θ Am s dmin
  have hθc : θ = deriv Υ Λc * c⁻¹ := congrArg _ hroot
  have hlim (p : ℝ) (hp : p ∈ Set.Icc 2 (b * c)) := by
    have h := (hω₂ (-2) 0 (by rw [hzero']) ξ hξ₁ (by rwa [hzero'])).1 p hp
    simp only [spatialAvg_eq_unit_cell, hfg hp] at h
    exact h
  have habc : a * c < b * c := mul_lt_mul_of_pos_right hab hc
  -- Step A2: the exponent `s(ξ)`
  have hs₂ : 1 - s ≤ (((1 + η₁) * θ : ℝ) : EReal) := by
    rw [hθc]
    exact (one_sub_roughestExponent_le ξ hξ₁ ω (mul_pos hΛ₀ hc)
      (hω₁ _ (hmem Λc hΛI) ξ hξ₁)).trans (EReal.coe_le_coe_iff.2 hleg)
  have hs₁ : (((1 - η₁) * θ : ℝ) : EReal) ≤ 1 - s := by
    rw [hθc]
    refine (EReal.coe_le_coe_iff.2 hβθ).trans (le_one_sub_of_le_one_sub ?_)
    rw [hβ]
    exact qirough_exponent_le_secant ξ hξ₁ ω (mul_pos ha₀ hc) habc (hlim _ hac)
      (hlim _ hbc).limsup_eq.ge
  -- Step A3: the local dimension
  have hβθ' : (1 - η₁) * θ ≤ β := hθc ▸ hβθ
  obtain ⟨x, hx, hxdim⟩ := hω₅ ξ hpos β fun m' z hU hU₀ ↦ by
    rw [hβ]
    refine qidim_secant_le_max_rate (F := fun n y ↦ Book.Ch02.vecNorm
      (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ)) hU
      (fun _ _ ↦ Book.Ch02.vecNorm_nonneg _) (mul_pos ha₀ hc).le habc ?_ (hlim _ hac).limsup_eq.le
    rw [← hfg hbc]
    exact ((hω₂ m' z hU ξ hξ₁ hU₀).1 _ hbc).liminf_eq.ge
  have hdim := localDim_deficit_mem (lo := (1 - η₁) * θ) hs₂ (le_iInf₂ (hω₄ ξ hξ₁).2)
    ((iInf₂_le x hx).trans (hxdim.trans (EReal.coe_le_coe_iff.2 (by linarith only [hβθ']))))
  rw [← hθc] at hlo hhi
  refine ⟨?_, (EReal.coe_le_coe_iff.2 hlo).trans hs₁, hs₂.trans (EReal.coe_le_coe_iff.2 hhi),
    (EReal.coe_le_coe_iff.2 (by linarith only [hlo])).trans hdim.1,
    hdim.2.trans (EReal.coe_le_coe_iff.2 (by linarith only [hhi]))⟩
  -- Step A4: the terminal order
  rw [← htm, ← htp, ← hcdef]
  exact sInf_terminal_order_mem hs₁ hs₂ (hmem tm htmI) (hmem tp htpI)
    (fun r hr ↦ ((hξ r hr _).2 rfl e' he').liminf_eq) hmono (hθc ▸ hrm) (hθc ▸ hrp)

end QuenchedIntermittency
