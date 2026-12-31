module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.TailFreezing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A decaying majorant for the tail at large scaled radii -/

public section

namespace SpontaneousStochasticity.Viscous

open Filter Topology
open DivergenceFormProcess.Decay

noncomputable section

private theorem tail_coefficient_scaling (d : ℕ) [NeZero d] (nu U w α : ℝ) :
    agmonTailL2Coefficient d nu (U * w) = agmonTailL2Coefficient d nu U * w ∧
    agmonTailGradientCoefficient d nu (U * w) α =
      agmonTailGradientCoefficient d nu U α * w ∧
    agmonTailRate d nu (U * w) α = agmonTailRate d nu U α / w := by
  unfold agmonTailL2Coefficient agmonTailGradientCoefficient agmonTailRate
  exact ⟨by ring, by ring, by rw [div_mul_eq_div_div]; ring⟩

private theorem tendsto_power_mul_exp_sqrt (C k c : ℝ) (hc : 0 < c) :
    Tendsto (fun s : ℝ => C * s ^ k * Real.exp (-(c * Real.sqrt s))) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun s : ℝ => Real.sqrt s) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * k) c hc).comp
    hsqrt
  have h' := h.const_mul C
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hs,
    show (1 / 2 : ℝ) * (2 * k) = k by ring]
  ring

/-- A tail whose upper coefficient is at most square-root growth and whose
ratio of outer to clipped radius has polynomial growth has a common
majorant vanishing at infinity. -/
theorem exists_viscous_frozen_tail_majorant {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {nu α U B p : ℝ} (hnu : 0 < nu) (hα : 0 < α) (hU : 0 < U)
    (hB : 1 ≤ B) (hp : 0 ≤ p) :
    ∃ b : ℝ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ {s s₀ Λ : ℝ}, 1 ≤ s → 0 < s₀ → s₀ ≤ s / 2 →
        0 < Λ → Λ ≤ U * Real.sqrt s → s / (2 * s₀) ≤ B * s ^ p →
        agmonTailFunctionFrozen d nu Λ nu α s s₀ ≤ b s := by
  let q : ℝ := (d : ℝ) / 2
  let I := agmonTailL2Coefficient d nu U
  let G := agmonTailGradientCoefficient d nu U α
  let F := 4 * agmonTailForcingCoefficient d α / nu
  let c := agmonTailRate d nu U α
  have hc : 0 < c := agmonTailRate_pos d hnu hU hα
  have hI : 0 ≤ I := agmonTailL2Coefficient_nonneg d hU.le
  have hG : 0 ≤ G := agmonTailGradientCoefficient_nonneg d hnu hU.le
  have hF : 0 ≤ F :=
    div_nonneg (mul_nonneg (by norm_num) (agmonTailForcingCoefficient_nonneg d α)) hnu.le
  have hq : 1 ≤ q := by
    change 1 ≤ (d : ℝ) / 2
    exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast hd)
  let C := (I + G) * B ^ q + F
  refine ⟨fun s => C * s ^ (p * q + 2) * Real.exp (-(c * Real.sqrt s)),
    tendsto_power_mul_exp_sqrt C _ c hc, ?_⟩
  intro s s₀ Λ hs hs₀ hclip hΛ hΛU hratio
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hw : 0 < Real.sqrt s := Real.sqrt_pos.2 hspos
  have hws : Real.sqrt s ≤ s := Real.sqrt_le_self_iff.2 (Or.inr hs)
  let w := Λ / U
  have hw0 : 0 < w := div_pos hΛ hU
  have hwle : w ≤ Real.sqrt s := (div_le_iff₀ hU).2 (by simpa only [mul_comm] using hΛU)
  have heq : U * w = Λ := by dsimp [w]; field_simp
  obtain ⟨hi, hg, hr⟩ := tail_coefficient_scaling d nu U w α
  rw [heq] at hi hg hr
  have hrate : c * Real.sqrt s ≤ agmonTailRate d nu Λ α * s := by
    rw [hr]
    change c * Real.sqrt s ≤ (c / w) * s
    have hh := div_le_div_of_nonneg_left hc.le hw0 hwle
    calc
      c * Real.sqrt s = (c / Real.sqrt s) * s := by
        field_simp
        exact Real.sq_sqrt hspos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh hspos.le
  have hratio1 : 1 ≤ s / (2 * s₀) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hratioPow : (s / (2 * s₀)) ^ q ≤ B ^ q * s ^ (p * q) := by
    rw [Real.rpow_mul hspos.le, ← Real.mul_rpow (zero_le_one.trans hB)
      (Real.rpow_nonneg hspos.le _)]
    exact Real.rpow_le_rpow (zero_le_one.trans hratio1) hratio (zero_le_one.trans hq)
  have hratioSub : (s / (2 * s₀)) ^ (q - 1) ≤ B ^ q * s ^ (p * q) :=
    (Real.rpow_le_rpow_of_exponent_le hratio1 (sub_le_self _ zero_le_one)).trans hratioPow
  have hsp : 1 ≤ s ^ (p * q) := Real.one_le_rpow hs (mul_nonneg hp (zero_le_one.trans hq))
  have hs2 : s ≤ s ^ (2 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (1 : ℝ) ≤ 2)
  have hfirst : I * w / s * (s / (2 * s₀)) ^ q ≤
      I * (B ^ q * s ^ (p * q) * s ^ (2 : ℝ)) := by
    have hw' : w / s ≤ s ^ (2 : ℝ) :=
      (div_le_self hw0.le hs).trans (hwle.trans (hws.trans hs2))
    calc
      _ = I * (w / s) * (s / (2 * s₀)) ^ q := by ring
      _ ≤ I * s ^ (2 : ℝ) * (B ^ q * s ^ (p * q)) := by
        gcongr
      _ = _ := by ring
  have hsecond : G * w * (s / (2 * s₀)) ^ (q - 1) ≤
      G * (B ^ q * s ^ (p * q) * s ^ (2 : ℝ)) := by
    calc
      _ ≤ G * s ^ (2 : ℝ) * (B ^ q * s ^ (p * q)) := by
        have := hwle.trans (hws.trans hs2)
        gcongr
      _ = _ := by ring
  have hthird : F * s₀ ^ 2 ≤ F * (s ^ (p * q) * s ^ (2 : ℝ)) := by
    rw [Real.rpow_two]
    have hsq : s₀ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs₀.le (by linarith) 2
    exact mul_le_mul_of_nonneg_left
      (hsq.trans (le_mul_of_one_le_left (sq_nonneg s) hsp)) hF
  unfold agmonTailFunctionFrozen
  rw [abs_of_pos hspos, abs_of_pos hs₀, hi, hg]
  change (I * w / s * (s / (2 * s₀)) ^ q +
    G * w * (s / (2 * s₀)) ^ (q - 1) +
    4 * agmonTailForcingCoefficient d α * s₀ ^ 2 / nu) *
      Real.exp (-(agmonTailRate d nu Λ α * s)) ≤ _
  rw [show 4 * agmonTailForcingCoefficient d α * s₀ ^ 2 / nu = F * s₀ ^ 2 by
    dsimp [F]; ring]
  have hbracket := add_le_add (add_le_add hfirst hsecond) hthird
  have hcombine :
      I * (B ^ q * s ^ (p * q) * s ^ (2 : ℝ)) +
        G * (B ^ q * s ^ (p * q) * s ^ (2 : ℝ)) +
        F * (s ^ (p * q) * s ^ (2 : ℝ)) = C * s ^ (p * q + 2) := by
    rw [Real.rpow_add hspos]
    unfold C
    ring
  rw [hcombine] at hbracket
  exact mul_le_mul hbracket (Real.exp_le_exp.mpr (neg_le_neg hrate))
    (Real.exp_pos _).le (by positivity)

end

end SpontaneousStochasticity.Viscous
