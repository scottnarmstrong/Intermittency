module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Left Riemann sums of a continuous function on `ℝ≥0` (upper bound)

For continuous `g : ℝ≥0 → ℝ` with `∫₀ᵘ g ≤ Λ`, the left Riemann sums over the `2ⁿ`-grid of `[0, u]`
are eventually `≤ Λ + 1` (uniform continuity on `[0, u]`).
-/

public section

open MeasureTheory Filter Topology Finset
open scoped NNReal

namespace MatrixChaos

/-- Left Riemann sums of a continuous function are eventually `≤ ∫₀ᵘ g + 1`. -/
theorem eventually_sum_mul_le_of_intervalIntegral_le (g : ℝ≥0 → ℝ) (hg : Continuous g) (u : ℝ≥0) (Λ : ℝ)
    (h : ∫ r in (0 : ℝ)..u, g r.toNNReal ≤ Λ) :
    ∀ᶠ n : ℕ in atTop, ∑ j ∈ range (2 ^ n), g (j * u / (2 ^ n : ℕ)) * ((u : ℝ) / (2 ^ n : ℕ)) ≤ Λ + 1 := by
  set f : ℝ → ℝ := fun r => g r.toNNReal with hf
  have hfc : Continuous f := hg.comp continuous_real_toNNReal
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) u)).uniformContinuousOn_of_continuous hfc.continuousOn)
    (1 / ((u : ℝ) + 1)) (by positivity)
  have hlarge : ∀ᶠ n : ℕ in atTop, (u : ℝ) / (2 ^ n : ℕ) < δ := by
    have := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_gt_atTop ((u : ℝ) / δ)
    filter_upwards [this] with n hn
    rw [div_lt_iff₀ hδ] at hn
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [hlarge] with n hn
  set N : ℕ := 2 ^ n with hN
  have hNpos : (0 : ℝ) < N := by positivity
  set a : ℕ → ℝ := fun k => k * u / N with ha
  have hmono : ∀ k, a k ≤ a (k + 1) := fun k => by
    simp only [ha]; push_cast; gcongr; linarith
  have hint : ∀ k, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k => hfc.intervalIntegrable _ _
  have hsum : ∑ k ∈ range N, ∫ r in a k..a (k + 1), f r = ∫ r in a 0..a N, f r :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint k
  have ha0 : a 0 = 0 := by simp [ha]
  have haN : a N = u := by simp [ha]; field_simp
  have hstep : ∀ k ∈ range N, g (k * u / N) * ((u : ℝ) / N) ≤
      (∫ r in a k..a (k + 1), f r) + 1 / ((u : ℝ) + 1) * ((u : ℝ) / N) := by
    intro k hk
    have hk' : k < N := mem_range.1 hk
    have hak : a k ∈ Set.Icc (0 : ℝ) u := ⟨by simp [ha]; positivity, by
      simp only [ha]; rw [div_le_iff₀ hNpos]
      nlinarith [mul_nonneg (sub_nonneg.2 (show (k : ℝ) ≤ N by exact_mod_cast hk'.le)) u.coe_nonneg]⟩
    have hlen : a (k + 1) - a k = (u : ℝ) / N := by simp only [ha]; push_cast; ring
    have hfa : f (a k) = g (k * u / N) := by
      simp only [hf, ha]
      rw [show ((k : ℝ) * u / N) = (((k * u / N : ℝ≥0)) : ℝ) by push_cast; rfl, Real.toNNReal_coe]
    have key : ∫ r in a k..a (k + 1), (f (a k) - 1 / ((u : ℝ) + 1)) ≤ ∫ r in a k..a (k + 1), f r := by
      refine intervalIntegral.integral_mono_on (hmono k) intervalIntegrable_const (hint k) fun r hr => ?_
      have hr' : r ∈ Set.Icc (0 : ℝ) u := ⟨le_trans hak.1 hr.1, by
        refine hr.2.trans ?_
        simp only [ha]; rw [div_le_iff₀ hNpos]; push_cast
        nlinarith [mul_nonneg (sub_nonneg.2 (show (k : ℝ) + 1 ≤ N by exact_mod_cast hk')) u.coe_nonneg]⟩
      have := hU _ hak _ hr' (by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.1])]
        linarith [hr.2, hlen])
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, hfa] at key
    nlinarith
  calc _ ≤ ∑ k ∈ range N, ((∫ r in a k..a (k + 1), f r) + 1 / ((u : ℝ) + 1) * ((u : ℝ) / N)) :=
        sum_le_sum hstep
    _ = (∫ r in (0 : ℝ)..u, f r) + 1 / ((u : ℝ) + 1) * u := by
        rw [sum_add_distrib, hsum, ha0, haN, sum_const, card_range, nsmul_eq_mul]
        congr 1
        field_simp
    _ ≤ Λ + 1 := by
        have : 1 / ((u : ℝ) + 1) * u ≤ 1 := by
          rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
        linarith

end MatrixChaos
