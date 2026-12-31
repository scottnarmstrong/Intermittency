module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import LagrangianIntermittency.Invariance.Parameters.Asymptotics

/-! # The parameters of §13: absorbing the tail constants in `ℙ[𝒢(y)ᶜ]`

`sections/10-clt.tex:67`: for `γ` small,
`8 exp(-c γ^{-1/3}|log γ|^{-6}) + C γ^{-d/12} exp(-3/(C_t γ |log γ|⁶)) ≤ exp(-(c/2) γ^{-1/3}|log γ|^{-6})`. -/

public section

namespace LagrangianIntermittency.Invariance

open Filter Topology Real

/-- The absorption of the constants in the bound for `ℙ[𝒢(y)ᶜ]`: there is `γ₃ > 0`, depending only on
`c₁, C₂, C_t, d`, with the displayed inequality for `0 < γ ≤ γ₃`. -/
theorem ltpar_Gc_bound {c₁ C₂ Ct : ℝ} (d : ℕ) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hCt : 0 < Ct) :
    ∃ γ₃ : ℝ, 0 < γ₃ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₃ →
      8 * exp (-(c₁ * (γ ^ (-(1 / 3 : ℝ)) * |Real.log γ| ^ (-6 : ℤ)))) +
        C₂ * γ ^ (-(d / 12 : ℝ)) * exp (-(3 / (Ct * γ * |Real.log γ| ^ 6))) ≤
      exp (-(c₁ / 2 * (γ ^ (-(1 / 3 : ℝ)) * |Real.log γ| ^ (-6 : ℤ)))) := by
  set Lmin : ℝ := max (Real.log (2 * max C₂ 1)) (2 * Real.log 16 / c₁) with hLmin
  have hd : (0 : ℝ) ≤ d / 12 + 1 := by positivity
  have e1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < 1 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun γ h ↦ h.2
  have e2 : ∀ᶠ γ : ℝ in 𝓝[>] 0, (d / 12 + 1) * (γ ^ (1 / 3 : ℝ) * |Real.log γ| ^ (7 : ℝ)) ≤ 1 := by
    have := (ltpar_tendsto_rpow_mul_log (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 7)).const_mul
      ((d : ℝ) / 12 + 1)
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  have e3 : ∀ᶠ γ : ℝ in 𝓝[>] 0, Lmin ≤ -Real.log γ := by
    filter_upwards [tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero (-Lmin)] with γ h
    linarith
  have e4 : ∀ᶠ γ : ℝ in 𝓝[>] 0, 1 + c₁ / 2 ≤ 3 / Ct * γ ^ (-(2 / 3 : ℝ)) :=
    ((ltpar_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
      (by positivity : 0 < 3 / Ct)).eventually_ge_atTop _
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨u, hu, fun γ hγ hγu ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hsub ⟨hγ, hγu⟩
  set L : ℝ := |Real.log γ| with hL
  have hlog : Real.log γ < 0 := Real.log_neg hγ h1
  have hLeq : L = -Real.log γ := by rw [hL, abs_of_neg hlog]
  rw [← hLeq] at h3
  have hL0 : 0 < L := by rw [hLeq]; linarith
  set x : ℝ := γ ^ (-(1 / 3 : ℝ)) * L ^ (-6 : ℤ) with hx
  have hx0 : 0 < x := by positivity
  -- x ≥ (d/12 + 1) L
  have hxL : (d / 12 + 1) * L ≤ x := by
    have : (d / 12 + 1) * L = (d / 12 + 1) * (γ ^ (1 / 3 : ℝ) * L ^ (7 : ℝ)) * x := by
      rw [hx, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, zpow_neg,
        Real.rpow_neg hγ.le]
      have h5 : γ ^ (1 / 3 : ℝ) * (γ ^ (1 / 3 : ℝ))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      field_simp
    rw [this]
    have h7 : (d / 12 + 1) * (γ ^ (1 / 3 : ℝ) * L ^ (7 : ℝ)) ≤ 1 := h2
    nlinarith
  have hLmin1 : Real.log (2 * max C₂ 1) ≤ L := (le_max_left _ _).trans h3
  have hLmin2 : 2 * Real.log 16 / c₁ ≤ L := (le_max_right _ _).trans h3
  -- first term
  have hA : 8 * exp (-(c₁ * x)) ≤ 1 / 2 * exp (-(c₁ / 2 * x)) := by
    have h16 : Real.log 16 ≤ c₁ / 2 * x := by
      have : 2 * Real.log 16 / c₁ ≤ x := hLmin2.trans (by nlinarith [show (0 : ℝ) ≤ d / 12 by positivity])
      rw [div_le_iff₀ hc₁] at this
      nlinarith
    have : (16 : ℝ) ≤ exp (c₁ / 2 * x) := by
      calc (16 : ℝ) = exp (Real.log 16) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.2 h16
    have e : exp (-(c₁ * x)) = exp (-(c₁ / 2 * x)) * exp (-(c₁ / 2 * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h8 : exp (-(c₁ / 2 * x)) * exp (c₁ / 2 * x) = 1 := by rw [← Real.exp_add]; simp
    rw [e]
    have hp := Real.exp_pos (-(c₁ / 2 * x))
    nlinarith [mul_pos hp hp, Real.exp_pos (c₁ / 2 * x)]
  -- second term
  have hw : 3 / (Ct * γ * L ^ 6) = 3 / Ct * γ ^ (-(2 / 3 : ℝ)) * x := by
    rw [hx, zpow_neg, Real.rpow_neg hγ.le, Real.rpow_neg hγ.le]
    have h6 : γ ^ (2 / 3 : ℝ) * γ ^ (1 / 3 : ℝ) = γ := by
      rw [← Real.rpow_add hγ]; norm_num
    have h6' : (γ ^ (2 / 3 : ℝ))⁻¹ * (γ ^ (1 / 3 : ℝ))⁻¹ = γ⁻¹ := by
      rw [← mul_inv, h6]
    calc 3 / (Ct * γ * L ^ 6) = 3 / Ct * ((γ ^ (2 / 3 : ℝ))⁻¹ * (γ ^ (1 / 3 : ℝ))⁻¹) * (L ^ 6)⁻¹ := by
          rw [h6']; field_simp
      _ = _ := by rw [zpow_ofNat]; ring
  have hwx : x + c₁ / 2 * x ≤ 3 / (Ct * γ * L ^ 6) := by
    rw [hw]
    nlinarith
  have hγd : γ ^ (-(d / 12 : ℝ)) = exp ((d / 12 : ℝ) * L) := by
    rw [Real.rpow_def_of_pos hγ, hLeq]; congr 1; ring
  have hC2 : C₂ ≤ max C₂ 1 := le_max_left _ _
  have hC20 : 0 < max C₂ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h2C : 2 * max C₂ 1 ≤ exp L := by
    calc 2 * max C₂ 1 = exp (Real.log (2 * max C₂ 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ exp L := Real.exp_le_exp.2 hLmin1
  have hB : C₂ * γ ^ (-(d / 12 : ℝ)) * exp (-(3 / (Ct * γ * L ^ 6))) ≤
      1 / 2 * exp (-(c₁ / 2 * x)) := by
    have h9 : exp (-(3 / (Ct * γ * L ^ 6))) ≤ exp (-x) * exp (-(c₁ / 2 * x)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h10 : 2 * max C₂ 1 * exp ((d / 12 : ℝ) * L) * exp (-x) ≤ 1 := by
      have : exp ((d / 12 : ℝ) * L) * exp (-x) ≤ exp (-L) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      calc 2 * max C₂ 1 * exp ((d / 12 : ℝ) * L) * exp (-x)
          = 2 * max C₂ 1 * (exp ((d / 12 : ℝ) * L) * exp (-x)) := by ring
        _ ≤ exp L * exp (-L) := mul_le_mul h2C this (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hp := Real.exp_pos (-(c₁ / 2 * x))
    have hq := Real.exp_pos (-x)
    have hr : 0 ≤ C₂ * γ ^ (-(d / 12 : ℝ)) := mul_nonneg hC₂ (Real.rpow_nonneg hγ.le _)
    calc C₂ * γ ^ (-(d / 12 : ℝ)) * exp (-(3 / (Ct * γ * L ^ 6)))
        ≤ C₂ * γ ^ (-(d / 12 : ℝ)) * (exp (-x) * exp (-(c₁ / 2 * x))) :=
          mul_le_mul_of_nonneg_left h9 hr
      _ ≤ max C₂ 1 * exp ((d / 12 : ℝ) * L) * (exp (-x) * exp (-(c₁ / 2 * x))) := by
          rw [hγd]; gcongr
      _ = 1 / 2 * (2 * max C₂ 1 * exp ((d / 12 : ℝ) * L) * exp (-x)) * exp (-(c₁ / 2 * x)) := by ring
      _ ≤ 1 / 2 * 1 * exp (-(c₁ / 2 * x)) := by gcongr
      _ = _ := by ring
  linarith

end LagrangianIntermittency.Invariance
