module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AnomalousScaling.Frozen.Defs.growthExponent
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convexity, monotonicity and the bounds for the exponent `ξ` (08:271-278)

Abstract assembly: `G p k = log₃ 𝒮⁰_p(k + 2)`; from the convexity and monotonicity of `G` in `p`
for every depth, the moment bound (e.B.moments) and `ξ₂ = γ`, the limit `ξ p = lim G p k / (k + 2)`
is convex, `ξ p / p` is nondecreasing, and (e.B.bounds), the bound at `2 + x` hold.
-/

public section

open Filter Topology AnomalousScaling

namespace IntermittentField

private theorem exexist_tendsto_k_div : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 1) :=
  tendsto_natCast_div_add_atTop (2 : ℝ)

private theorem exexist_tendsto_inv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- A linear-growth bound passes to the slope. -/
theorem exexist_abs_sub_le {g : ℕ → ℝ} {ξ α b c : ℝ}
    (hg : Tendsto (fun k : ℕ ↦ g k / ((k : ℝ) + 2)) atTop (𝓝 ξ))
    (hb : ∀ k : ℕ, |g k - α * k| ≤ b + c * k) : |ξ - α| ≤ c := by
  have h1 : Tendsto (fun k : ℕ ↦ |g k / ((k : ℝ) + 2) - α * ((k : ℝ) / ((k : ℝ) + 2))|) atTop
      (𝓝 |ξ - α * 1|) :=
    (hg.sub (exexist_tendsto_k_div.const_mul α)).abs
  have h2 : Tendsto (fun k : ℕ ↦ b * (1 / ((k : ℝ) + 2)) + c * ((k : ℝ) / ((k : ℝ) + 2))) atTop
      (𝓝 (b * 0 + c * 1)) :=
    (exexist_tendsto_inv.const_mul b).add (exexist_tendsto_k_div.const_mul c)
  simp only [mul_one, mul_zero, zero_add] at h1 h2
  refine le_of_tendsto_of_tendsto' h1 h2 fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have e1 : g k / ((k : ℝ) + 2) - α * ((k : ℝ) / ((k : ℝ) + 2)) = (g k - α * k) / ((k : ℝ) + 2) := by
    field_simp
  have e2 : b * (1 / ((k : ℝ) + 2)) + c * ((k : ℝ) / ((k : ℝ) + 2)) = (b + c * k) / ((k : ℝ) + 2) := by
    field_simp
  rw [e1, e2, abs_div, abs_of_pos hk]
  exact div_le_div_of_nonneg_right (hb k) hk.le

private theorem exexist_growth_nonneg (d : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ growthExponent d p := by
  unfold growthExponent; positivity

private theorem exexist_growth_two (d : ℕ) : growthExponent d 2 = 1 := by
  unfold growthExponent
  have : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  field_simp
  ring

/-- **Convexity, monotonicity, (e.B.bounds) and the bound at `2 + x`.** -/
theorem exexist_assemble {d : ℕ} {γ CL h pstar : ℝ} (hγ : 0 < γ) (hCL : 0 ≤ CL) (hh : 1 ≤ h)
    (hp4 : 4 ≤ pstar) {G : ℝ → ℕ → ℝ} {ξ : ℝ → ℝ}
    (hlim : ∀ p, 2 ≤ p → p ≤ pstar → Tendsto (fun k : ℕ ↦ G p k / ((k : ℝ) + 2)) atTop (𝓝 (ξ p)))
    (hconv : ∀ p q t : ℝ, 2 ≤ p → p ≤ pstar → 2 ≤ q → q ≤ pstar → 0 < t → t < 1 → ∀ k : ℕ,
      G (t * p + (1 - t) * q) k ≤ t * G p k + (1 - t) * G q k)
    (hmono : ∀ p q : ℝ, 2 ≤ p → p ≤ q → q ≤ pstar → ∀ k : ℕ, G p k / p ≤ G q k / q)
    (hbd : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ k : ℕ,
      |G p k - γ * growthExponent d p * k| ≤ CL * p * Real.sqrt γ + CL / h * γ * growthExponent d p * k)
    (h2 : ξ 2 = γ) :
    ConvexOn ℝ (Set.Icc 2 pstar) ξ ∧ MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 pstar) ∧
      (∀ p : ℝ, 2 ≤ p → p ≤ pstar →
        max (p * γ / 2) (γ * growthExponent d p * (1 - (1 + 3 * CL) / h)) ≤ ξ p ∧
          ξ p ≤ γ * growthExponent d p * (1 + (1 + 3 * CL) / h)) ∧
      ∀ x : ℝ, 0 < x → x ≤ h ^ (-(1 / 2 : ℝ)) →
        ξ (2 + x) - γ * growthExponent d (2 + x) ≤ (1 + 3 * CL) * γ * x * h ^ (-(1 / 2 : ℝ)) := by
  have hh0 : 0 < h := by linarith
  have hconvex : ConvexOn ℝ (Set.Icc 2 pstar) ξ := by
    refine ⟨convex_Icc _ _, fun p hp q hq a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp
    rcases hb.eq_or_lt with rfl | hb0
    · obtain rfl : a = 1 := by linarith
      simp
    have hb' : b = 1 - a := by linarith
    subst hb'
    refine le_of_tendsto_of_tendsto' (hlim _ ?_ ?_)
      (((hlim p hp.1 hp.2).const_mul a).add ((hlim q hq.1 hq.2).const_mul (1 - a))) fun k ↦ ?_
    · nlinarith [hp.1, hq.1]
    · nlinarith [hp.2, hq.2]
    · have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (hconv p q a hp.1 hp.2 hq.1 hq.2 ha0 (by linarith) k) hk.le
  have hmon : MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 pstar) := by
    intro p hp q hq hpq
    have hp0 : 0 < p := by linarith [hp.1]
    have hq0 : 0 < q := by linarith [hq.1]
    refine le_of_tendsto_of_tendsto' ((hlim p hp.1 hp.2).div_const p) ((hlim q hq.1 hq.2).div_const q)
      fun k ↦ ?_
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [div_right_comm, div_right_comm (G q k)]
    exact div_le_div_of_nonneg_right (hmono p q hp.1 hpq hq.2 k) hk.le
  have hxi : ∀ p : ℝ, 2 ≤ p → p ≤ pstar → |ξ p - γ * growthExponent d p| ≤ CL / h * γ * growthExponent d p :=
    fun p hp1 hp2 ↦ exexist_abs_sub_le (hlim p hp1 hp2) (hbd p hp1 hp2)
  have hbounds : ∀ p : ℝ, 2 ≤ p → p ≤ pstar →
      max (p * γ / 2) (γ * growthExponent d p * (1 - (1 + 3 * CL) / h)) ≤ ξ p ∧
        ξ p ≤ γ * growthExponent d p * (1 + (1 + 3 * CL) / h) := by
    intro p hp1 hp2
    have hA := exexist_growth_nonneg d (by linarith : 0 ≤ p)
    have hb := abs_le.1 (hxi p hp1 hp2)
    have hgA : 0 ≤ γ * growthExponent d p := by positivity
    have hC : CL / h ≤ (1 + 3 * CL) / h := div_le_div_of_nonneg_right (by linarith) hh0.le
    refine ⟨max_le ?_ ?_, ?_⟩
    · have := hmon ⟨le_rfl, by linarith⟩ ⟨hp1, hp2⟩ hp1
      simp only [h2] at this
      rw [div_le_div_iff₀ (by norm_num) (by linarith)] at this
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left hC hgA]
    · nlinarith [mul_le_mul_of_nonneg_left hC hgA]
  refine ⟨hconvex, hmon, hbounds, fun x hx hxt ↦ ?_⟩
  set t := h ^ (-(1 / 2 : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hh0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (by norm_num)
  have htt : t * t * h = 1 := by
    rw [ht, ← Real.rpow_add hh0, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  have hmem2 : (2 : ℝ) ∈ Set.Icc 2 pstar := ⟨le_rfl, by linarith⟩
  have hmem3 : 2 + t ∈ Set.Icc 2 pstar := ⟨by linarith, by linarith⟩
  have hl0 : 0 ≤ 1 - x / t := by rw [sub_nonneg, div_le_one ht0]; exact hxt
  have hl1 : 0 ≤ x / t := by positivity
  have hcv := hconvex.2 hmem2 hmem3 hl0 hl1 (by ring)
  simp only [smul_eq_mul] at hcv
  have hpt : (1 - x / t) * 2 + x / t * (2 + t) = 2 + x := by field_simp; ring
  rw [hpt, h2] at hcv
  have hb3 := (abs_le.1 (hxi (2 + t) hmem3.1 hmem3.2)).2
  have hA2 : growthExponent d 2 = 1 := exexist_growth_two d
  have hdd : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hAq : ∀ q : ℝ, growthExponent d q = q * (q + d) / (2 * ((d : ℝ) + 2)) := fun q ↦ rfl
  have hA3 : growthExponent d (2 + t) ≤ 3 := by
    rw [hAq, div_le_iff₀ (by positivity)]
    nlinarith
  have ha2t : 0 ≤ growthExponent d (2 + t) := exexist_growth_nonneg d (by linarith)
  have e1 : (1 - x / t) * γ + x / t * (γ * growthExponent d (2 + t)) - γ * growthExponent d (2 + x) =
      γ * x * (t - x) / (2 * ((d : ℝ) + 2)) := by
    rw [hAq (2 + x), hAq (2 + t)]
    field_simp
    ring
  have e2 : x / t * (CL / h) = x * CL * t := by
    field_simp
    nlinarith [htt]
  have e3 : x / t * (CL / h * γ * growthExponent d (2 + t)) ≤ 3 * CL * γ * x * t := by
    have : x / t * (CL / h * γ * growthExponent d (2 + t)) =
        (x / t * (CL / h)) * (γ * growthExponent d (2 + t)) := by ring
    rw [this, e2]
    have := mul_le_mul_of_nonneg_left hA3 (by positivity : 0 ≤ x * CL * t * γ)
    nlinarith
  have e4 : γ * x * (t - x) / (2 * ((d : ℝ) + 2)) ≤ γ * x * t := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ γ * x * t := by positivity
    have h1 : (1 : ℝ) ≤ 2 * ((d : ℝ) + 2) := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith [mul_nonneg (mul_nonneg hγ.le hx.le) (by linarith : 0 ≤ x)]
  have hl : x / t * (γ * growthExponent d (2 + t) + CL / h * γ * growthExponent d (2 + t)) =
      x / t * (γ * growthExponent d (2 + t)) + x / t * (CL / h * γ * growthExponent d (2 + t)) := by
    ring
  nlinarith [mul_le_mul_of_nonneg_left hb3 hl1]

end IntermittentField
