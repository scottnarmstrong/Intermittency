module

public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Ext.Upd.Roughest.CellMoments
import QuenchedIntermittency.Ext.Upd.Roughest.CellRates

/-! # The upper rates of one realization above a secant

`sections/12-order.tex:545-554` (Step 9d of the proof of Theorem 3.19), for a fixed realization and
slope. Here `1 - s(ξ)` is written with `roughestExponent`, and all rates are taken in `EReal`.
-/

public section

open Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency

/-- If `Y ≤ Z ^ θ X ^ (1 - θ)` and `X`, `Y` have the rates `x`, `y`, then the lower rate of `Z` is at
least `(y - (1 - θ) x) / θ`; the values `0` and `∞` of `Z` are allowed. -/
theorem lowerLogRate_ge_of_interpolation {X Y Z : ℕ → ℝ≥0∞} {x y θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (h : ∀ k, Y k ≤ Z k ^ θ * X k ^ (1 - θ))
    (hX : Tendsto (fun k : ℕ ↦ ENNReal.log (X k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
      (𝓝 (x : EReal)))
    (hY : Tendsto (fun k : ℕ ↦ ENNReal.log (Y k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
      (𝓝 (y : EReal))) :
    (((y - (1 - θ) * x) / θ : ℝ) : EReal) ≤ lowerLogRate Z := by
  by_contra hlt
  obtain ⟨r, hr₁, hr₂⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  have hr₃ : r * θ < y - (1 - θ) * x := (lt_div_iff₀ hθ₀).1 (EReal.coe_lt_coe_iff.1 hr₂)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (y - (1 - θ) * x - r * θ) / 2 := ⟨_, rfl⟩
  have hε₀ : 0 < ε := by linarith only [hε, hr₃]
  have hYk := hY.eventually_const_lt
    (show ((y - ε : ℝ) : EReal) < y from EReal.coe_lt_coe_iff.2 (sub_lt_self _ hε₀))
  have hXk := hX.eventually_lt_const
    (show (x : EReal) < ((x + ε : ℝ) : EReal) from EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε₀))
  obtain ⟨k, hZ, hYk, hXk⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hr₁).and_eventually
    (hYk.and hXk)).exists
  have hk := Common.qicommon_logRate_mono (h k) k
  rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow,
    EReal.right_distrib_of_nonneg_of_ne_top (Common.qicommon_logRate_coeff_nonneg k)
      (EReal.coe_ne_top _), mul_assoc, mul_assoc] at hk
  have hk' := hYk.trans_le (hk.trans (add_le_add
    (mul_le_mul_of_nonneg_left hZ.le (EReal.coe_nonneg.2 hθ₀.le))
    (mul_le_mul_of_nonneg_left hXk.le (EReal.coe_nonneg.2 (sub_pos.2 hθ₁).le))))
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hk'
  nlinarith only [hk', hε, hε₀, hθ₀, mul_pos hθ₀ hε₀]

/-- The order above which `Q < A`, when `Q = A` on `[2, a]` and `Q < A` above `b`. -/
theorem sInf_strict_order_mem {Q A : ℝ → EReal} {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (heq : ∀ p : ℝ, 2 ≤ p → p ≤ a → Q p = A p) (hlt : ∀ p : ℝ, b < p → Q p < A p) :
    sInf {r : ℝ | 2 ≤ r ∧ Q r < A r} ∈ Set.Icc a b := by
  have hmem {r : ℝ} (hr : b < r) : r ∈ {r : ℝ | 2 ≤ r ∧ Q r < A r} :=
    ⟨(ha.trans hab).trans hr.le, hlt r hr⟩
  refine ⟨le_csInf ⟨b + 1, hmem (lt_add_one b)⟩ fun r hr ↦ ?_,
    le_of_forall_gt_imp_ge_of_dense fun r hr ↦ csInf_le ⟨2, fun s hs ↦ hs.1⟩ (hmem hr)⟩
  by_contra h
  exact hr.2.ne (heq r hr.1 (not_le.1 h).le)

variable {d : ℕ} [NeZero d]

/-- (e.ord9.leg): `ρ_ξ = 1 - s(ξ) ≤ (x + d) / q` if the upper rate of order `q` is at most `x`. -/
theorem one_sub_roughestExponent_le (ξ : Vec d) (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d)
    {q x : ℝ} (hq : 0 < q) (hx : upperLogRate (fun k ↦ ENNReal.ofReal
      (inviscidSpatialAvg q 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤ (x : EReal)) :
    1 - roughestExponent ξ hξ ω ≤ (((x + d) / q : ℝ) : EReal) := by
  have h := (qirough_spatial_rate_bounds ξ hξ ω hq).1.trans hx
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    mul_comm, ← EReal.coe_add] at h
  rw [EReal.coe_div]
  exact (EReal.le_div_iff_mul_le (EReal.coe_pos.2 hq) (EReal.coe_ne_top _)).2 h

/-- `x / q ≤ ρ_ξ = 1 - s(ξ)` if the upper rate of order `q` is at least `x`; with `q = 2` and Step 9c
this is `ρ_ξ ≥ ξ_2 / 2`. -/
theorem le_one_sub_roughestExponent (ξ : Vec d) (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d)
    {q x : ℝ} (hq : 0 < q) (hx : (x : EReal) ≤ upperLogRate (fun k ↦ ENNReal.ofReal
      (inviscidSpatialAvg q 0 (-((k : ℤ) + 2)) (by omega) ξ ω))) :
    ((x / q : ℝ) : EReal) ≤ 1 - roughestExponent ξ hξ ω := by
  rw [EReal.coe_div]
  exact (EReal.div_le_iff_le_mul (EReal.coe_pos.2 hq) (EReal.coe_ne_top _)).2
    (hx.trans (qirough_spatial_rate_bounds ξ hξ ω hq).2)

/-- `Q⁺(r;ξ) ≤ x + (r - t) ρ_ξ` for `r > t` if `Q⁺(t;ξ) ≤ x`, by (e.l.s) for the maximum over the
cells. -/
theorem upperLogRate_spatial_le_line (ξ : Vec d) (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d)
    {t r x : ℝ} (ht : 0 < t) (htr : t < r) (hx : upperLogRate (fun k ↦ ENNReal.ofReal
      (inviscidSpatialAvg t 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤ (x : EReal)) :
    upperLogRate (fun k ↦ ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤
      (x : EReal) + ((r - t : ℝ) : EReal) * (1 - roughestExponent ξ hξ ω) := by
  have hrt : 0 < r - t := sub_pos.2 htr
  have hρ := one_sub_roughestExponent_le ξ hξ ω ht hx
  rw [← qirough_maximum_rate ξ hξ ω] at hρ ⊢
  unfold upperLogRate at hx hρ ⊢
  have hmax := mul_le_mul_of_nonneg_left hρ (EReal.coe_nonneg.2 hrt.le)
  rw [← EReal.coe_mul, ← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hrt.le)
    (EReal.coe_ne_top _)] at hmax
  rw [← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hrt.le) (EReal.coe_ne_top _)]
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun k ↦ ?_))
    ((EReal.limsup_add_le (.inr (hmax.trans_lt (EReal.coe_lt_top _)).ne)
      (.inl (hx.trans_lt (EReal.coe_lt_top _)).ne)).trans (add_le_add hx le_rfl))
  have hB := (qirough_cell_moment_bounds k ht.le ξ hξ ω).1
  have hk := Common.qicommon_logRate_mono
    (ENNReal.ofReal_le_ofReal (qirough_cell_moment_secant k ht htr.le ξ hξ ω)) k
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB _), ← ENNReal.ofReal_rpow_of_nonneg hB hrt.le,
    ENNReal.log_mul_add, ENNReal.log_rpow, EReal.right_distrib_of_nonneg_of_ne_top
      (Common.qicommon_logRate_coeff_nonneg k) (EReal.coe_ne_top _), mul_assoc] at hk
  exact hk.trans_eq (add_comm _ _)

/-- The conclusion of Step 9d for one slope: if `Q⁺(b;ξ) ≤ y` and the secant slope
`β = (y - x) / (b - a)` satisfies (e.ord9.sec), `bβ - y > d`, then `Q⁺(r;ξ)` lies strictly below the
line `y + (r - b) β`, for every `r > b`. -/
theorem upperLogRate_spatial_lt_line (ξ : Vec d) (hξ : vecNorm ξ = 1) (ω : ℤ → ShellField d)
    {b r y β : ℝ} (hb : 0 < b) (hbr : b < r) (hy : upperLogRate (fun k ↦ ENNReal.ofReal
      (inviscidSpatialAvg b 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤ (y : EReal))
    (hβ : (d : ℝ) < b * β - y) :
    upperLogRate (fun k ↦ ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) <
      ((y + (r - b) * β : ℝ) : EReal) := by
  have hrb : 0 < r - b := sub_pos.2 hbr
  have hc : (y + d) / b < β := (div_lt_iff₀ hb).2 (by linarith only [hβ])
  have h := (upperLogRate_spatial_le_line ξ hξ ω hb hbr hy).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (one_sub_roughestExponent_le ξ hξ ω hb hy)
      (EReal.coe_nonneg.2 hrb.le)) (y : EReal))
  rw [← EReal.coe_mul, ← EReal.coe_add] at h
  exact h.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith only [mul_lt_mul_of_pos_left hc hrb]))

end QuenchedIntermittency
