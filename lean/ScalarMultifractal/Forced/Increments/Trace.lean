module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import IntermittentField.Exponents.Oscillation.Sum.Holder
import LagrangianIntermittency.InviscidRes.Exponent.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Endpoint values of a continuous function and its increments

A one-dimensional trace estimate, used to bound the mean gradients `(∇u)_Q` over the cells of any
grid by increments of `u` (`sections/14-forced.tex:163`: there the cube `U` has its centre in
`3^{m'-2} ℤ^d`, here the centre is arbitrary). The means of `φ` over the intervals of length
`2^{-i} h` at an end of `[a, a + h]` converge to the value of `φ` there, and two consecutive means
differ by a mean of the increment `φ(s + 2^{-i-1} h) - φ(s)`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- Jensen's inequality for a convex power and the lower average. -/
theorem laverage_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ≥0∞) {p : ℝ}
    (hp : 1 ≤ p) :
    (⨍⁻ x, g x ∂μ) ^ p ≤ ⨍⁻ x, g x ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have h := LagrangianIntermittency.lrexp_laverage_rpow_le μ (fun x ↦ g x ^ p) (s := p⁻¹)
    (by positivity)
    (inv_le_one_of_one_le₀ hp)
  simp only [ENNReal.rpow_rpow_inv hp0.ne'] at h
  exact (ENNReal.le_rpow_inv_iff hp0).1 h

/-- The mean of `φ` over `[x, x + t]`. -/
private noncomputable def slab (φ : ℝ → ℝ) (x t : ℝ) : ℝ := t⁻¹ * ∫ s in x..x + t, φ s

/-- The mean over `[x, x + 2t]` and the means over its two halves. -/
private theorem slab_two {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    edist (slab φ x (2 * t)) (slab φ x t) ≤ ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo x (x + t), ‖φ (s + t) -
      φ s‖ₑ ∧
    edist (slab φ x (2 * t)) (slab φ (x + t) t) ≤
      ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo x (x + t), ‖φ (s + t) - φ s‖ₑ := by
  have hi (a b : ℝ) : IntervalIntegrable φ volume a b := hφ.intervalIntegrable a b
  have hs : ∫ s in x..x + 2 * t, φ s = (∫ s in x..x + t, φ s) + ∫ s in x + t..x + t + t, φ s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    congr 1
    ring
  have hd : ∫ s in x..x + t, (φ (s + t) - φ s) = (∫ s in x + t..x + t + t, φ s) -
    ∫ s in x..x + t, φ s := by
    have hs' : Continuous fun s ↦ φ (s + t) := by fun_prop
    rw [intervalIntegral.integral_sub (hs'.intervalIntegrable _ _) (hi _ _),
      intervalIntegral.integral_comp_add_right]
  have hD : ‖∫ s in x..x + t, (φ (s + t) - φ s)‖ₑ ≤ ∫⁻ s in Ioo x (x + t), ‖φ (s + t) - φ s‖ₑ := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    exact enorm_integral_le_lintegral_enorm _
  have key {z : ℝ} (hz : |z| = (2 * t)⁻¹ * |∫ s in x..x + t, (φ (s + t) - φ s)|) :
      ENNReal.ofReal |z| ≤ ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo x (x + t), ‖φ (s + t) - φ s‖ₑ := by
    rw [hz, ENNReal.ofReal_mul (by positivity), ← Real.enorm_eq_ofReal_abs]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hD
    exact inv_anti₀ ht (by linarith)
  have h2 : 0 ≤ (2 * t)⁻¹ := by positivity
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  constructor <;> refine key ?_
  · rw [← abs_of_nonneg h2, ← abs_mul, hd, slab, slab, hs]
    congr 1
    field_simp
    ring
  · rw [← abs_of_nonneg h2, ← abs_mul, hd, slab, slab, hs, abs_sub_comm]
    congr 1
    field_simp
    ring

/-- Means over intervals shrinking to a point. -/
private theorem tendsto_slab {φ : ℝ → ℝ} (hφ : Continuous φ) {e : ℝ} {x t : ℕ → ℝ}
    (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝 0)) (h : ∀ n, x n ≤ e ∧ e ≤ x n + t n) :
    Tendsto (fun n ↦ slab φ (x n) (t n)) atTop (𝓝 (φ e)) := by
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 (hφ.continuousAt (x := e)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht0.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : slab φ (x n) (t n) - φ e = (t n)⁻¹ * ∫ s in x n..x n + t n, (φ s - φ e) := by
    rw [intervalIntegral.integral_sub (hφ.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, slab, mul_sub,
        inv_mul_cancel_left₀ (ht n).ne']
  have h2 : ‖∫ s in x n..x n + t n, (φ s - φ e)‖ ≤ ε / 2 * |x n + t n - x n| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith [ht n])] at hs
    rw [← dist_eq_norm]
    refine (hc ?_).le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hN n hn.le, h n, hs.1, hs.2]
  rw [add_sub_cancel_left, abs_of_pos (ht n)] at h2
  rw [dist_eq_norm, h1, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (ht n).le),
    inv_mul_lt_iff₀ (ht n)]
  exact h2.trans_lt (by nlinarith only [ht n, hε])

/-- **The trace estimate**: the difference of the values of `φ` at the ends of `[a, a + h]` and the
moments of the increments `φ(s + 2^{-i-1} h) - φ(s)` over the interval, with any geometric weight
`θ < 1`. -/
theorem enorm_sub_rpow_le_tsum {p : ℝ} (hp : 1 < p) {θ : ℝ≥0∞} (h0 : θ ≠ 0) (h1 : θ < 1) {φ : ℝ → ℝ}
    (hφ : Continuous φ)
    (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖φ (a + h) - φ a‖ₑ ^ p ≤ 2 ^ p * (1 - θ)⁻¹ ^ (p - 1) * ∑' i : ℕ, θ ^ i * (θ ^ i)⁻¹ ^ p *
      (ENNReal.ofReal (h / 2 ^ (i + 1))⁻¹ * ∫⁻ s in Ioo a (a + h), ‖φ (s + h / 2 ^ (i + 1)) -
        φ s‖ₑ ^ p) := by
  have hp0 : 0 < p := by linarith
  let t (i : ℕ) : ℝ := h / 2 ^ i
  have ht (i : ℕ) : 0 < t i := by positivity
  have ht2 (i : ℕ) : t i = 2 * t (i + 1) := by simp only [t, pow_succ]; field_simp
  have htl (i : ℕ) : 2 * t (i + 1) ≤ h := ht2 i ▸ div_le_self hh.le (one_le_pow₀ one_le_two)
  have ht0 : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  let I (i : ℕ) : ℝ≥0∞ := ENNReal.ofReal (t (i + 1))⁻¹ * ∫⁻ s in Ioo a (a + h), ‖φ (s + t (i + 1)) -
    φ s‖ₑ ^ p
  -- one step at either end
  have hstep (i : ℕ) {x : ℝ} (hx : a ≤ x) (hx' : x + t (i + 1) ≤ a + h) :
      ENNReal.ofReal (t (i + 1))⁻¹ * ∫⁻ s in Ioo x (x + t (i + 1)), ‖φ (s + t (i + 1)) - φ s‖ₑ ≤
        I i ^ p⁻¹ := by
    rw [ENNReal.le_rpow_inv_iff hp0]
    have hv : volume.restrict (Ioo x (x + t (i + 1))) univ = ENNReal.ofReal (t (i + 1)) := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left]
    have hJ := laverage_rpow_le (volume.restrict (Ioo x (x + t (i + 1))))
      (fun s ↦ ‖φ (s + t (i + 1)) - φ s‖ₑ) hp.le
    rw [laverage_eq, laverage_eq, hv, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ← ENNReal.ofReal_inv_of_pos (ht (i + 1))] at hJ
    exact hJ.trans (mul_le_mul' le_rfl (lintegral_mono_set (Ioo_subset_Ioo hx hx')))
  have hL : edist (slab φ a (t 0)) (φ a) ≤ ∑' i, I i ^ p⁻¹ := by
    refine edist_le_tsum_of_edist_le_of_tendsto₀ (f := fun i ↦ slab φ a (t i)) _ (fun i ↦ ?_)
      (tendsto_slab hφ ht ht0 fun n ↦ ⟨le_rfl, by linarith [ht n]⟩)
    simp only [Nat.succ_eq_add_one, ht2 i]
    exact (slab_two hφ a (ht (i + 1))).1.trans (hstep i le_rfl (by linarith [htl i, ht (i + 1)]))
  have hR : edist (slab φ a (t 0)) (φ (a + h)) ≤ ∑' i, I i ^ p⁻¹ := by
    have e0 : a = a + h - t 0 := by simp [t]
    nth_rw 1 [e0]
    refine edist_le_tsum_of_edist_le_of_tendsto₀ (f :=
      fun i ↦ slab φ (a + h - t i) (t i)) _ (fun i ↦ ?_)
      (tendsto_slab hφ ht ht0 fun n ↦ ⟨by linarith [ht n], by linarith⟩)
    have e1 : a + h - t (i + 1) = a + h - t i + t (i + 1) := by linarith [ht2 i]
    simp only [Nat.succ_eq_add_one]
    rw [e1]
    nth_rw 2 [ht2 i]
    exact (slab_two hφ _ (ht (i + 1))).2.trans
      (hstep i (by linarith [htl i, ht2 i]) (by linarith [ht2 i, ht (i + 1)]))
  have hsum : ‖φ (a + h) - φ a‖ₑ ≤ 2 * ∑' i, θ ^ i * ((θ ^ i)⁻¹ * I i ^ p⁻¹) := by
    rw [← edist_eq_enorm_sub, two_mul]
    have e (i : ℕ) : θ ^ i * ((θ ^ i)⁻¹ * I i ^ p⁻¹) = I i ^ p⁻¹ := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ h0) (ENNReal.pow_ne_top h1.ne_top),
        one_mul]
    simp only [e]
    exact (edist_triangle_left _ _ _).trans (add_le_add hR hL)
  refine (ENNReal.rpow_le_rpow hsum hp0.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
  refine mul_le_mul' le_rfl ((IntermittentField.exosc_tsum_rpow_le hp (fun i ↦ θ ^ i)
    (fun i ↦ (θ ^ i)⁻¹ * I i ^ p⁻¹) (ENNReal.tsum_geometric θ).le).trans_eq ?_)
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.rpow_inv_rpow hp0.ne', mul_assoc]

end ScalarMultifractal.Forced
