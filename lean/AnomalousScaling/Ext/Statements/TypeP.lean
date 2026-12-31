module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Algsuperdiff.Section3.Provider.CoarseEllipticity.GridWeights

/-!
# Elementary inequalities for powers and weighted sums

The two-point inequality behind the von Bahr-Esseen bound for martingales in `L^p`, `1 ≤ p ≤ 2`,
Jensen's inequality for infinite weighted sums, and the size of the geometric series of ratio
`3^{-s}`.
-/

public section

open scoped ENNReal

namespace AnomalousScaling

private theorem rpow_tangent {p y a : ℝ} (hp : 1 ≤ p) (hy : 0 < y) :
    y ^ p - |a| ^ p ≤ p * y ^ (p - 1) * (y - a) := by
  have hy1 : y ^ p = y ^ (p - 1) * y := by
    rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
  rcases le_or_gt 0 a with ha | ha
  · have h := one_add_mul_self_le_rpow_one_add (s := a / y - 1) (by
      have : 0 ≤ a / y := by positivity
      linarith) hp
    rw [add_sub_cancel, Real.div_rpow ha hy.le, le_div_iff₀ (by positivity), hy1] at h
    rw [abs_of_nonneg ha, hy1]
    have h2 : (1 + p * (a / y - 1)) * (y ^ (p - 1) * y) = y ^ (p - 1) * (y + p * (a - y)) := by
      field_simp
    rw [h2] at h
    linarith
  · have h1 : 0 ≤ |a| ^ p := by positivity
    have h2 : 0 ≤ y ^ (p - 1) := by positivity
    have h3 : y ≤ p * (y - a) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 h2
    rw [hy1]
    linarith

private theorem rpow_sub_le {q x y : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ q - x ^ q ≤ (y - x) ^ q := by
  have h := Real.rpow_add_le_add_rpow (sub_nonneg.2 hxy) hx hq hq1
  rw [sub_add_cancel] at h
  linarith

/-- For `1 ≤ p ≤ 2` there is, for every `a`, a slope `c` with
`|a + x|^p ≤ |a|^p + c x + 4 |x|^p` for all `x`. -/
theorem exists_abs_add_rpow_le {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (a : ℝ) :
    ∃ c : ℝ, ∀ x : ℝ, |a + x| ^ p ≤ |a| ^ p + c * x + 4 * |x| ^ p := by
  have hp0 : 0 < p := by linarith
  -- the case `a > 0`
  have key : ∀ a : ℝ, 0 < a → ∀ x : ℝ,
      |a + x| ^ p ≤ |a| ^ p + p * a ^ (p - 1) * x + 4 * |x| ^ p := by
    intro a ha x
    have hxp : |x| ^ p = |x| ^ (p - 1) * |x| := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp [hp0.ne']
      · rw [← Real.rpow_add_one (abs_pos.2 hx).ne', sub_add_cancel]
    have hq : 0 ≤ p - 1 := by linarith
    have hq1 : p - 1 ≤ 1 := by linarith
    have hX : 0 ≤ |x| ^ (p - 1) := by positivity
    rcases lt_trichotomy 0 (a + x) with hy | hy | hy
    · have h1 := rpow_tangent (a := a) hp hy
      rw [add_sub_cancel_left] at h1
      rw [abs_of_pos hy]
      have h2 : ((a + x) ^ (p - 1) - a ^ (p - 1)) * x ≤ |x| ^ (p - 1) * |x| := by
        rcases le_total 0 x with hx | hx
        · have := rpow_sub_le hq hq1 ha.le (by linarith : a ≤ a + x)
          rw [add_sub_cancel_left] at this
          rw [abs_of_nonneg hx]
          gcongr
        · have := rpow_sub_le hq hq1 hy.le (by linarith : a + x ≤ a)
          rw [sub_add_cancel_left] at this
          rw [abs_of_nonpos hx]
          nlinarith
      have h3 : 0 ≤ |x| ^ (p - 1) * |x| := by positivity
      rw [hxp]
      nlinarith
    · have hx : x = -a := by linarith
      rw [← hy, abs_zero, Real.zero_rpow hp0.ne', hx, abs_neg, abs_of_pos ha]
      have h1 : a ^ p = a ^ (p - 1) * a := by rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
      have h2 : 0 ≤ a ^ (p - 1) * a := by positivity
      rw [h1]
      nlinarith
    · have hx : |x| = a + |a + x| := by
        rw [abs_of_neg hy, abs_of_neg (by linarith)]
        ring
      have h1 : |a + x| ^ p ≤ |x| ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp0.le
      have h2 : a ^ (p - 1) ≤ |x| ^ (p - 1) :=
        Real.rpow_le_rpow ha.le (by linarith [abs_nonneg (a + x)]) hq
      have h3 : p * a ^ (p - 1) * |x| ≤ 2 * |x| ^ (p - 1) * |x| := by gcongr
      have h4 : p * a ^ (p - 1) * x = -(p * a ^ (p - 1) * |x|) := by
        rw [abs_of_neg (by linarith : x < 0)]
        ring
      have h5 : 0 ≤ |a| ^ p := by positivity
      rw [h4]
      rw [hxp] at h1 ⊢
      nlinarith [mul_nonneg hX (abs_nonneg x)]
  rcases lt_trichotomy 0 a with ha | ha | ha
  · exact ⟨_, key a ha⟩
  · refine ⟨0, fun x ↦ ?_⟩
    rw [← ha, zero_add, zero_mul, add_zero]
    have h1 : 0 ≤ |x| ^ p := by positivity
    have h2 : (0 : ℝ) ≤ |(0 : ℝ)| ^ p := by positivity
    linarith
  · refine ⟨-(p * (-a) ^ (p - 1)), fun x ↦ ?_⟩
    have h := key (-a) (by linarith) (-x)
    rw [← neg_add, abs_neg, abs_neg, abs_neg] at h
    linarith

/-- The mean of `|a + x_i|^p` for `x_i` of mean zero, `1 ≤ p ≤ 2`. -/
theorem sum_abs_add_rpow_le {ι : Type*} (D : Finset ι) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (a : ℝ)
    {x : ι → ℝ} (hx : ∑ i ∈ D, x i = 0) :
    ∑ i ∈ D, |a + x i| ^ p ≤ D.card * |a| ^ p + 4 * ∑ i ∈ D, |x i| ^ p := by
  obtain ⟨c, hc⟩ := exists_abs_add_rpow_le hp hp2 a
  refine (Finset.sum_le_sum fun i _ ↦ hc (x i)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx,
    Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]

/-- Jensen's inequality for infinite weighted sums. -/
theorem tsum_mul_rpow_le {p : ℝ} (hp : 1 ≤ p) (w x : ℕ → ℝ≥0∞) :
    (∑' n, w n * x n) ^ p ≤ (∑' n, w n) ^ (p - 1) * ∑' n, w n * x n ^ p := by
  have hp0 : 0 < p := by linarith
  have h : ∑' n, w n * x n ≤ (∑' n, w n) ^ (1 - p⁻¹) * (∑' n, w n * x n ^ p) ^ p⁻¹ := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    refine (ENNReal.inner_le_weight_mul_Lp_of_nonneg _ hp w x).trans ?_
    have h1 : 0 ≤ 1 - p⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp)
    gcongr
    · exact ENNReal.sum_le_tsum _
    · exact ENNReal.sum_le_tsum _
  refine (ENNReal.rpow_le_rpow h hp0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, sub_mul, one_mul, inv_mul_cancel₀ hp0.ne']

/-- The geometric series of ratio `3^{-s}`. -/
theorem tsum_three_rpow_neg_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-s)) ≤ ENNReal.ofReal (3 / s) := by
  have h0 : (0 : ℝ) ≤ 3 ^ (-s) := by positivity
  have hlt : (3 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow : ∀ n : ℕ, ((3 : ℝ) ^ n) ^ (-s) = (3 ^ (-s)) ^ n := fun n ↦
    (Real.rpow_pow_comm (by norm_num) _ _).symm
  simp only [hpow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
    (summable_geometric_of_lt_one h0 hlt), tsum_geometric_of_lt_one h0 hlt]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  rw [div_eq_mul_inv]
  linarith [Algsuperdiff.Section3.Provider.CoarseEllipticity.one_sub_rpow_neg_inv_le hs]

/-- The mean over a finite set of a family of series. -/
theorem ofReal_mean_le_tsum {ι : Type*} {D : Finset ι} {c : ℝ≥0∞} {F : ι → ℝ} {G : ℕ → ι → ℝ}
    (hF : ∀ i ∈ D, 0 ≤ F i) (hG : ∀ n, ∀ i ∈ D, 0 ≤ G n i)
    (h : ∀ i ∈ D, ENNReal.ofReal (F i) ≤ c * ∑' n, ENNReal.ofReal (G n i)) :
    ENNReal.ofReal ((D.card : ℝ)⁻¹ * ∑ i ∈ D, F i) ≤
      c * ∑' n, ENNReal.ofReal ((D.card : ℝ)⁻¹ * ∑ i ∈ D, G n i) := by
  have hD : (0 : ℝ) ≤ (D.card : ℝ)⁻¹ := by positivity
  have h1 : ∀ n, ENNReal.ofReal ((D.card : ℝ)⁻¹ * ∑ i ∈ D, G n i) =
      ENNReal.ofReal (D.card : ℝ)⁻¹ * ∑ i ∈ D, ENNReal.ofReal (G n i) := fun n ↦ by
    rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_sum_of_nonneg (hG n)]
  simp only [h1]
  rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_sum_of_nonneg hF, ENNReal.tsum_mul_left,
    mul_left_comm]
  gcongr
  rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable, Finset.mul_sum]
  exact Finset.sum_le_sum h

end AnomalousScaling
