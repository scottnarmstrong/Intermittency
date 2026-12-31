module

public import MatrixChaos.Composition.Law.Jacobian.Back
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The accumulated intensity of the backward Euler schemes

The reversed time variable turns the clock sum into a right-endpoint Riemann sum. Both the
Riemann error and the largest clock step are controlled on the compact time interval.
-/

public section

open MeasureTheory Filter Topology Finset
open scoped NNReal

namespace MatrixChaos

private theorem backClock_riemann_right (f : ℝ → ℝ) (hf : Continuous f) (u : ℝ≥0) :
    Tendsto (fun n : ℕ => ∑ j ∈ range (2 ^ n),
      f (((j + 1 : ℕ) : ℝ) * u / (2 ^ n : ℕ)) * ((u : ℝ) / (2 ^ n : ℕ)))
      atTop (𝓝 (∫ r in (0 : ℝ)..u, f r)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  let e := ε / ((u : ℝ) + 1)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) u)).uniformContinuousOn_of_continuous hf.continuousOn)
    e he
  have hlarge := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_gt_atTop ((u : ℝ) / δ)
  refine eventually_atTop.1 ?_
  filter_upwards [hlarge] with n hn
  let N : ℕ := 2 ^ n
  let Δ := (u : ℝ) / N
  let a := fun k : ℕ => (k : ℝ) * Δ
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hΔ : 0 ≤ Δ := div_nonneg u.coe_nonneg hN.le
  have hδΔ : Δ < δ := by
    change (u : ℝ) / (2 ^ n : ℕ) < δ
    rw [div_lt_iff₀ hN]
    rw [div_lt_iff₀ hδ] at hn
    simpa [N, mul_comm, Nat.cast_pow] using hn
  have hstep (k : ℕ) : a (k + 1) - a k = Δ := by simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = u := by dsimp [a, Δ]; field_simp
  have ham : Monotone a := fun i j h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hΔ
  have hi (k : ℕ) := hf.intervalIntegrable (μ := volume) (a k) (a (k + 1))
  have hs : ∑ k ∈ range N, ∫ r in a k..a (k + 1), f r = ∫ r in (0 : ℝ)..u, f r := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hi k), ha0, haN]
  have hb (k : ℕ) (hk : k ∈ range N) :
      |f (a (k + 1)) * Δ - ∫ r in a k..a (k + 1), f r| ≤ e * Δ := by
    have hk' : k + 1 ≤ N := Nat.succ_le_of_lt (mem_range.1 hk)
    have hka : 0 ≤ a k := by rw [← ha0]; exact ham zero_le
    have hk1 : a (k + 1) ≤ u := by rw [← haN]; exact ham hk'
    have hkk := ham (Nat.le_succ k)
    have hconst : (∫ _r in a k..a (k + 1), f (a (k + 1))) = f (a (k + 1)) * Δ := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul, mul_comm]
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hi k), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e) fun r hr => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hkk] at hr
      have hrd : dist (a (k + 1)) r < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.2)]
        exact (sub_le_sub_left hr.1.le _).trans_lt ((hstep k).symm ▸ hδΔ)
      simpa only [Real.dist_eq, Real.norm_eq_abs] using
        (hmod _ ⟨hka.trans hkk, hk1⟩ _ ⟨hka.trans hr.1.le, hr.2.trans hk1⟩ hrd).le
    · rw [hstep, abs_of_nonneg hΔ]
  rw [Real.dist_eq, ← hs, ← sum_sub_distrib]
  calc
    _ = |∑ k ∈ range N, (f (a (k + 1)) * Δ - ∫ r in a k..a (k + 1), f r)| := by
      congr 2 with k
      simp only [a, Δ, N, div_eq_mul_inv, mul_assoc]
    _ ≤ ∑ _k ∈ range N, e * Δ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)
    _ = e * u := by rw [sum_const, card_range, nsmul_eq_mul]; dsimp [Δ]; field_simp
    _ < ε := by
      dsimp [e]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith only [hε]

/-- The dyadic backward clocks have vanishing mesh and endpoint tending to the integrated intensity. -/
theorem backClock_dyadic (g : ℝ≥0 → ℝ) (hg : Continuous g) (hg0 : ∀ r, 0 ≤ g r)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∃ δ : ℕ → ℝ≥0, Tendsto δ atTop (𝓝 0) ∧ ∀ n k, k < 2 ^ n →
      backClock g s t (2 ^ n) (k + 1) ≤ backClock g s t (2 ^ n) k + δ n) ∧
    Tendsto (fun n : ℕ => backClock g s t (2 ^ n) (2 ^ n)) atTop
      (𝓝 (∫ r in (s : ℝ)..t, g r.toNNReal).toNNReal) := by
  let u := t - s
  let f : ℝ → ℝ := fun r => g ((t : ℝ) - r).toNNReal
  have hf : Continuous f := hg.comp (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))
  have he (v : ℝ≥0) : f v = g (t - v) := rfl
  have hi : ∫ r in (0 : ℝ)..u, f r = ∫ r in (s : ℝ)..t, g r.toNNReal := by
    calc
      _ = ∫ r in (t : ℝ) - u..(t : ℝ) - 0, g r.toNNReal :=
        intervalIntegral.integral_comp_sub_left (fun r : ℝ => g r.toNNReal) t
      _ = _ := by rw [sub_zero, show (t : ℝ) - u = s by rw [NNReal.coe_sub hst]; ring]
  constructor
  · obtain ⟨M, hM⟩ := ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) u)).image hf).bddAbove
    refine ⟨fun n => M.toNNReal * (u / (2 ^ n : ℕ)), ?_, ?_⟩
    · apply NNReal.tendsto_coe.1
      have hN := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
      have h := (tendsto_const_nhds (x := (u : ℝ))).div_atTop hN
      simpa only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, Nat.cast_pow,
        Nat.cast_ofNat, NNReal.coe_ofNat, NNReal.coe_zero, mul_zero] using h.const_mul (M.toNNReal : ℝ)
    · intro n k hk
      let v : ℝ≥0 := (k + 1 : ℕ) * u / (2 ^ n : ℕ)
      have hv : v ≤ u := by
        rw [div_le_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)) zero_le).trans_eq
          (mul_comm _ _)
      have hvM : f v ≤ M := hM ⟨v, ⟨v.coe_nonneg, NNReal.coe_le_coe.2 hv⟩, rfl⟩
      rw [he] at hvM
      rw [backClock_step]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal hvM)
        (zero_le (a := u / (2 ^ n : ℕ)))) _
  · apply NNReal.tendsto_coe.1
    rw [Real.coe_toNNReal _ (intervalIntegral.integral_nonneg (by exact_mod_cast hst) fun r _ => hg0 _)]
    rw [← hi]
    convert backClock_riemann_right f hf u using 1
    funext n
    simp only [backClock, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      Real.coe_toNNReal _ (hg0 _)]
    refine sum_congr rfl fun k _ => ?_
    rw [← he]
    push_cast
    rfl

end MatrixChaos
