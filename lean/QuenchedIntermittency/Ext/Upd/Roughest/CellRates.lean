module

public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import QuenchedIntermittency.Ext.Upd.Roughest.CellMoments
import QuenchedIntermittency.Ext.Upd.Roughest.LogAlgebra

/-! # Roughest-cell and spatial moment rates

The maximum versus average comparison in `sections/11-large.tex:12`, including
zero cell values, and the maximum readout used in the secant estimate.
-/

public section

open Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem roughest_limsup_add_real (a : ℝ) (u : ℕ → EReal) :
    limsup (fun k ↦ (a : EReal) + u k) atTop = (a : EReal) + limsup u atTop := by
  let c : ℕ → EReal := fun _ ↦ a
  change limsup (c + u) atTop = _
  rw [add_comm c u, add_comm (a : EReal)]
  have hs : limsup c atTop = a := limsup_const _
  have hi : liminf c atTop = a := liminf_const _
  refine le_antisymm ?_ ?_
  · simpa only [hs] using EReal.limsup_add_le (u := u) (v := c) (f := atTop)
      (.inr (hs.trans_ne (EReal.coe_ne_top _))) (.inr (hs.trans_ne (EReal.coe_ne_bot _)))
  · simpa only [hi] using (EReal.le_limsup_add (u := u) (v := c) (f := atTop))

/-- The upper rate of the maximum of the cell gradients is `1 - s(ξ)`. -/
theorem qirough_maximum_rate (ξ : Vec d) (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d) :
    upperLogRate (fun k ↦ ENNReal.ofReal
      ((3 : ℝ) ^ ((k : ℤ) + 2) * roughestCell ((k : ℤ) + 2) (by omega) ξ hξ ω)) =
        1 - roughestExponent ξ hξ ω := by
  let u (k : ℕ) := ENNReal.log
    (ENNReal.ofReal (roughestCell ((k : ℤ) + 2) (by omega) ξ hξ ω)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)
  have heq (k : ℕ) : ENNReal.log (ENNReal.ofReal
      ((3 : ℝ) ^ ((k : ℤ) + 2) * roughestCell ((k : ℤ) + 2) (by omega) ξ hξ ω)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) = 1 + u k := by
    rw [ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _), ← Real.rpow_intCast]
    push_cast
    simpa only [one_mul, ENNReal.rpow_one, EReal.coe_one, u] using
      qirough_log_scaled_power k 1 1 (ENNReal.ofReal (roughestCell ((k : ℤ) + 2) (by omega) ξ hξ ω))
  unfold upperLogRate roughestExponent
  rw [show (fun k ↦ -(u k)) = -u from rfl, EReal.liminf_neg]
  simp only [heq]
  rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, roughest_limsup_add_real, sub_eq_add_neg, neg_neg]

/-- At every positive order the upper rate lies between `p (1 - s) - d`
and `p (1 - s)`. This form also applies when the maximum has rate `-∞`. -/
theorem qirough_spatial_rate_bounds (ξ : Vec d) (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d)
    {p : ℝ} (hp : 0 < p) :
    let a := upperLogRate (fun k ↦ ENNReal.ofReal
      (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
    let ρ := 1 - roughestExponent ξ hξ ω
    (p : EReal) * ρ - ((d : ℝ) : EReal) ≤ a ∧ a ≤ (p : EReal) * ρ := by
  intro a ρ
  let X (k : ℕ) := ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)
  let B (k : ℕ) := (3 : ℝ) ^ ((k : ℤ) + 2) * roughestCell ((k : ℤ) + 2) (by omega) ξ hξ ω
  let f (k : ℕ) := ENNReal.log (X k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)
  let g (k : ℕ) := ENNReal.log (ENNReal.ofReal (B k)) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)
  have hlim : limsup g atTop = ρ := qirough_maximum_rate ξ hξ ω
  have H (k : ℕ) : ((-(d : ℝ) : ℝ) : EReal) + (p : EReal) * g k ≤ f k ∧
      f k ≤ (p : EReal) * g k := by
    obtain ⟨hb, hl, hu⟩ := qirough_cell_moment_bounds k hp.le ξ hξ ω
    change 0 ≤ B k at hb
    change B k ^ p / ((3 : ℝ) ^ (d * k)) ≤ _ at hl
    have hscale : (3 : ℝ) ^ (-(d : ℝ) * ((k : ℝ) + 2)) ≤ (((3 : ℝ) ^ (d * k)))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      push_cast
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [neg_mul, neg_le_neg_iff, mul_add]
      exact le_add_of_nonneg_right (by positivity)
    have hlow := (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hb _)).trans
      ((by rw [div_eq_inv_mul] : (((3 : ℝ) ^ (d * k)))⁻¹ * B k ^ p =
        B k ^ p / ((3 : ℝ) ^ (d * k))) ▸ hl)
    have hlow' := Common.qicommon_logRate_mono (ENNReal.ofReal_le_ofReal hlow) k
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hb hp.le,
      qirough_log_scaled_power] at hlow'
    change inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω ≤ B k ^ p at hu
    have hhigh := Common.qicommon_logRate_mono (ENNReal.ofReal_le_ofReal hu) k
    rw [← ENNReal.ofReal_rpow_of_nonneg hb hp.le] at hhigh
    have he := qirough_log_scaled_power k 0 p (ENNReal.ofReal (B k))
    simp only [zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul, EReal.coe_zero, zero_add] at he
    rw [he] at hhigh
    exact ⟨hlow', hhigh⟩
  have hm := EReal.limsup_const_mul_of_nonneg_of_ne_top (f := atTop) (u := g)
    (c := (p : EReal)) (by exact_mod_cast hp.le) (EReal.coe_ne_top _)
  have hlo := limsup_le_limsup (f := atTop) (Eventually.of_forall fun k ↦ (H k).1)
  have hhi := limsup_le_limsup (f := atTop) (Eventually.of_forall fun k ↦ (H k).2)
  rw [roughest_limsup_add_real, hm, hlim, EReal.coe_neg, add_comm] at hlo
  rw [hm, hlim] at hhi
  exact ⟨hlo, hhi⟩

/-- The order bounds and the large-order limit of Theorem 3.15(a) hold
pathwise, with the definitions and extended-real conventions. -/
theorem qirough_large_order (ξ : Vec d) (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d) :
    (∀ p : ℝ, 2 ≤ p →
      (p : EReal) * roughestExponent ξ hξ ω ≤ (p : EReal) - upperLogRate (fun k ↦
        ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ∧
      (p : EReal) - upperLogRate (fun k ↦
        ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤
        (p : EReal) * roughestExponent ξ hξ ω + ((d : ℝ) : EReal)) ∧
    Tendsto (fun p : ℝ ↦ upperLogRate (fun k ↦
        ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
        ((p⁻¹ : ℝ) : EReal)) atTop (𝓝 (1 - roughestExponent ξ hξ ω)) := by
  let a (p : ℝ) := upperLogRate (fun k ↦
    ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω))
  let s := roughestExponent ξ hξ ω
  let ρ := 1 - s
  change (∀ p : ℝ, 2 ≤ p → (p : EReal) * s ≤ (p : EReal) - a p ∧
    (p : EReal) - a p ≤ (p : EReal) * s + ((d : ℝ) : EReal)) ∧
    Tendsto (fun p : ℝ ↦ a p * ((p⁻¹ : ℝ) : EReal)) atTop (𝓝 ρ)
  constructor
  · intro p hp
    have hp0 : 0 < p := zero_lt_two.trans_le hp
    have ⟨hl, hu⟩ := qirough_spatial_rate_bounds ξ hξ ω hp0
    change (p : EReal) * (1 - s) - ((d : ℝ) : EReal) ≤ a p at hl
    change a p ≤ (p : EReal) * (1 - s) at hu
    have hp1 : (0 : EReal) ≤ (p : EReal) := by exact_mod_cast hp0.le
    rw [EReal.mul_sub_of_nonneg_of_ne_top hp1 (EReal.coe_ne_top _), mul_one] at hl hu
    constructor
    · exact (EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).2
        (add_comm (p * s) (a p) ▸
          (EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).1 hu)
    · have hl' : (p : EReal) - ((p : EReal) * s + ((d : ℝ) : EReal)) ≤ a p := by
        simpa only [sub_eq_add_neg, EReal.neg_add (.inr (EReal.coe_ne_top _))
          (.inr (EReal.coe_ne_bot _)), add_assoc] using hl
      have h := EReal.sub_le_sub (le_refl (p : EReal)) hl'
      conv at h =>
        rhs
        rw [show (p : EReal) - ((p : EReal) * s + ((d : ℝ) : EReal)) =
          (p : EReal) + -((p : EReal) * s + ((d : ℝ) : EReal)) from rfl,
          EReal.sub_add_cancel_left, neg_neg]
      exact h
  · let l (p : ℝ) := ρ + ((-(d : ℝ) * p⁻¹ : ℝ) : EReal)
    have hε : Tendsto (fun p : ℝ ↦ ((-(d : ℝ) * p⁻¹ : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
      have h : Tendsto (fun p : ℝ ↦ -(d : ℝ) * p⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-(d : ℝ))
      exact (continuous_coe_real_ereal.tendsto 0).comp h
    have hl : Tendsto l atTop (𝓝 ρ) := by
      have hc : Tendsto (fun _ : ℝ ↦ ρ) atTop (𝓝 ρ) := tendsto_const_nhds
      have h := (EReal.continuousAt_add (p := (ρ, 0)) (.inr (EReal.coe_ne_bot 0))
        (.inr (EReal.coe_ne_top 0))).tendsto.comp (hc.prodMk_nhds hε)
      simpa only [Function.comp_def, l, add_zero] using h
    refine hl.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      have h := (qirough_spatial_rate_bounds ξ hξ ω hp).1
      change (p : EReal) * ρ - ((d : ℝ) : EReal) ≤ a p at h
      have hmul := mul_le_mul_of_nonneg_right h (show (0 : EReal) ≤ ((p⁻¹ : ℝ) : EReal) by
        exact_mod_cast (inv_nonneg.mpr hp.le))
      rw [EReal.sub_mul_of_nonneg_of_ne_top (by exact_mod_cast inv_nonneg.mpr hp.le)
        (EReal.coe_ne_top _), mul_comm (p : EReal) ρ, mul_assoc, ← EReal.coe_mul,
        mul_inv_cancel₀ hp.ne', EReal.coe_one, mul_one, ← EReal.coe_mul, sub_eq_add_neg,
        ← EReal.coe_neg, ← neg_mul] at hmul
      exact hmul
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      have h := (qirough_spatial_rate_bounds ξ hξ ω hp).2
      change a p ≤ (p : EReal) * ρ at h
      have hmul := mul_le_mul_of_nonneg_right h (show (0 : EReal) ≤ ((p⁻¹ : ℝ) : EReal) by
        exact_mod_cast (inv_nonneg.mpr hp.le))
      rwa [mul_comm (p : EReal) ρ, mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hp.ne',
        EReal.coe_one, mul_one] at hmul

end QuenchedIntermittency
