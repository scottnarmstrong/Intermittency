module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# From two-sided bounds to exponents

Step 3 of the proof of Theorem 3.20 (`sections/12-paths.tex:54-56`): the exponent in the depth and the exponent in the
time of a quantity `J` with `3^{a + (x - ε) N} ≤ J ≤ 3^{a + (x + ε) N}`, and the passage from sequences to all small
viscosities at each depth.
-/

public section

open Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Paths.Fixed

/-- The exponent in the depth, with positivity and finiteness. -/
theorem rate_of_bounds {J : ℝ≥0∞} {a x ε N : ℝ} (hN : 0 < N)
    (hl : ENNReal.ofReal ((3 : ℝ) ^ (a + (x - ε) * N)) ≤ J)
    (hu : J ≤ ENNReal.ofReal ((3 : ℝ) ^ (a + (x + ε) * N))) :
    0 < J ∧ J < ⊤ ∧ |Real.logb 3 ((3 : ℝ) ^ (-a) * J.toReal) / N - x| ≤ ε := by
  have h0 : 0 < J := (ENNReal.ofReal_pos.2 (by positivity)).trans_le hl
  have ht : J < ⊤ := hu.trans_lt ENNReal.ofReal_lt_top
  have hJ : 0 < J.toReal := ENNReal.toReal_pos h0.ne' ht.ne
  have h1 := (Real.le_logb_iff_rpow_le (b := 3) (by norm_num) hJ).2 ((ENNReal.ofReal_le_iff_le_toReal ht.ne).1 hl)
  have h2 := (Real.logb_le_iff_le_rpow (b := 3) (by norm_num) hJ).2
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hu)
  refine ⟨h0, ht, ?_⟩
  rw [Real.logb_mul (by positivity) hJ.ne', Real.logb_rpow (by norm_num) (by norm_num), abs_sub_le_iff,
    sub_le_iff_le_add, sub_le_comm, div_le_iff₀ hN, le_div_iff₀ hN]
  constructor <;> nlinarith only [h1, h2]

/-- The exponent in the time: `L` is the logarithm of the ratio of the times and `a + p N` replaces `a`. -/
theorem time_rate_of_rate {J a x p g B L ε N : ℝ} (hJ : 0 < J) (hg : 1 ≤ g) (hN : 0 < N) (hε : 0 ≤ ε)
    (hL : |L + g * N * Real.log 3| ≤ B) (hB : 2 * B ≤ N * Real.log 3)
    (hB' : 2 * (|p - x| * B) ≤ ε * (N * Real.log 3))
    (h : |Real.logb 3 ((3 : ℝ) ^ (-a) * J) / N - x| ≤ ε) :
    L ≠ 0 ∧ |Real.log ((3 : ℝ) ^ (-(a + p * N)) * J) / L - (p - x) / g| ≤ 3 * ε := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set y : ℝ := N * Real.log 3 with hy
  have hy0 : 0 < y := mul_pos hN hl
  set θ : ℝ := Real.logb 3 ((3 : ℝ) ^ (-a) * J) / N - x with hθ
  have e : Real.log ((3 : ℝ) ^ (-(a + p * N)) * J) = -(p - x - θ) * y := by
    have h1 : Real.logb 3 ((3 : ℝ) ^ (-a) * J) = (x + θ) * N := by rw [hθ]; field_simp; ring
    rw [Real.logb, div_eq_iff hl.ne', Real.log_mul (by positivity) hJ.ne', Real.log_rpow (by norm_num)] at h1
    rw [Real.log_mul (by positivity) hJ.ne', Real.log_rpow (by norm_num), hy]
    linear_combination h1
  have hgy : y ≤ g * y := le_mul_of_one_le_left hy0.le hg
  have eL : g * N * Real.log 3 = g * y := by rw [hy]; ring
  rw [eL] at hL
  have hL1 : g * y / 2 ≤ -L := by linarith [(abs_le.1 hL).2]
  have hL0 : L < 0 := by linarith
  refine ⟨hL0.ne, ?_⟩
  have hg0 : 0 < g := by linarith
  have e2 : -(p - x - θ) * y / L - (p - x) / g = (g * y * θ - (p - x) * (L + g * y)) / (L * g) := by
    rw [div_sub_div _ _ hL0.ne hg0.ne']
    ring
  have h3 : |(p - x) * (L + g * y)| ≤ |p - x| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
  have h4 : |g * y * θ| ≤ g * y * ε := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h5 : g * y / 2 ≤ -L * g := hL1.trans (le_mul_of_one_le_right (by linarith) hg)
  have h6 : ε * y ≤ ε * (g * y) := mul_le_mul_of_nonneg_left hgy hε
  rw [e, e2, abs_div, abs_of_neg (mul_neg_of_neg_of_pos hL0 hg0), div_le_iff₀ (by nlinarith only [h5, hgy, hy0])]
  refine (abs_sub _ _).trans ?_
  nlinarith only [h3, h4, h6, hB', mul_le_mul_of_nonneg_left h5 hε]

/-- A limit from closed bounds. -/
theorem tendsto_of_forall_abs_sub_le {f : ℕ → ℝ} {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, |f k - x| ≤ ε) :
    Tendsto f atTop (𝓝 x) :=
  Metric.tendsto_nhds.2 fun ε hε ↦ (h (ε / 2) (half_pos hε)).mono fun _ hk ↦ hk.trans_lt (half_lt_self hε)

/-- Bounds which hold eventually pass to the upper and to the lower limit. -/
theorem limsup_liminf_mem_Icc {α : Type*} {F : Filter α} [F.NeBot] {f : α → ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ᶠ v in F, a ≤ f v ∧ f v ≤ b) :
    limsup f F ∈ Set.Icc a b ∧ liminf f F ∈ Set.Icc a b := by
  have h1 : a ≤ liminf f F := le_liminf_of_le (by isBoundedDefault) (h.mono fun _ h ↦ h.1)
  have h2 : limsup f F ≤ b := limsup_le_of_le (by isBoundedDefault) (h.mono fun _ h ↦ h.2)
  have h3 : liminf f F ≤ limsup f F := liminf_le_limsup
  exact ⟨⟨h1.trans h3, h2⟩, h1, h3.trans h2⟩

/-- A property which holds eventually along every admissible sequence holds eventually for all admissible values. -/
theorem eventually_forall_of_forall_seq {α : Type*} {Q R : ℕ → α → Prop} (hQ : ∀ N, ∃ v, Q N v)
    (h : ∀ v : ℕ → α, (∀ N, Q N (v N)) → ∀ᶠ N in atTop, R N (v N)) : ∀ᶠ N in atTop, ∀ v, Q N v → R N v := by
  have hw : ∀ N, ∃ v, Q N v ∧ (R N v → ∀ w, Q N w → R N w) := by
    intro N
    by_cases hN : ∀ w, Q N w → R N w
    · obtain ⟨v, hv⟩ := hQ N
      exact ⟨v, hv, fun _ ↦ hN⟩
    · push Not at hN
      obtain ⟨v, hv, hR⟩ := hN
      exact ⟨v, hv, fun h ↦ absurd h hR⟩
  choose v hv hR using hw
  exact (h v hv).mono hR

end ScalarMultifractal.Paths.Fixed
