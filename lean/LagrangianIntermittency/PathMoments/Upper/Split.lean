module

public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import SpontaneousStochasticity.Tight.DiscountedExit

/-! # The upper bound of §12: the decomposition of the path and the summation

`sections/09-path.tex:127-143`: the pathwise bound `(e.mp.decomposition)` of `𝖬*_t` by the
oscillations of `u` on the cubes which the path has not left, Minkowski's inequality for finitely
many terms, and the Gaussian series `∑ 3^k e^{-c 9^k/p} ≤ ¾ (π p/c)^{1/2}`. -/

public section

open MeasureTheory Homogenization SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- **`(e.mp.decomposition)`** (`sections/09-path.tex:128-131`). Let `g k` bound the oscillation of
`u` on `V k ⊆ U` for `1 ≤ k < N`, and let `g N` bound `|𝖬|` on the whole path. Then `𝖬*_t` is at
most the sum over `1 ≤ k ≤ N` of `g k`, restricted for `k ≥ 2` to the event that the path has left
`V (k - 1)` before time `t`. -/
theorem ljupB_pathMaxIncrement_le_sum {U : Set (Vec d)} {u : Vec d → ℝ} {t : ℝ≥0}
    {w : ContinuousPath (Vec d)} (V : ℕ → Set (Vec d)) (g : ℕ → ℝ≥0∞) {N : ℕ} (hN : 1 ≤ N)
    (hVU : ∀ k, 1 ≤ k → k < N → V k ⊆ U)
    (hosc : ∀ k, 1 ≤ k → k < N → ∀ x ∈ V k, ∀ x' ∈ V k, ENNReal.ofReal |u x - u x'| ≤ g k)
    (htop : ∀ s, ENNReal.ofReal |pathIncrement U u s w| ≤ g N) :
    pathMaxIncrement U u t w ≤ ∑ k ∈ Finset.Icc 1 N,
      {w' : ContinuousPath (Vec d) | k = 1 ∨ ContinuousPath.exitTime (V (k - 1)) w' ≤ t}.indicator
        (fun _ ↦ g k) w := by
  classical
  have hex : ∃ k, 1 ≤ k ∧ (k = N ∨ (t : ℝ≥0∞) < ContinuousPath.exitTime (V k) w) :=
    ⟨N, hN, Or.inl rfl⟩
  obtain ⟨hk1, hk⟩ := Nat.find_spec hex
  have hkN : Nat.find hex ≤ N := Nat.find_min' hex ⟨hN, Or.inl rfl⟩
  set k := Nat.find hex with hkdef
  have hmem : w ∈ {w' : ContinuousPath (Vec d) |
      k = 1 ∨ ContinuousPath.exitTime (V (k - 1)) w' ≤ t} := by
    rcases eq_or_lt_of_le hk1 with h | h
    · exact Or.inl h.symm
    · have := Nat.find_min hex (show k - 1 < Nat.find hex by omega)
      rw [not_and, not_or, not_lt] at this
      exact Or.inr (this (by omega)).2
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
    (Finset.mem_Icc.2 ⟨hk1, hkN⟩))
  rw [Set.indicator_of_mem hmem]
  refine iSup₂_le fun s hs ↦ ?_
  rcases eq_or_lt_of_le hkN with h | h
  · rw [h]
    exact htop s
  have ht : (t : ℝ≥0∞) < ContinuousPath.exitTime (V k) w := hk.resolve_left h.ne
  have hV : ∀ r ≤ s, w r ∈ V k := fun r hr ↦
    ContinuousPath.mem_of_lt_exitTime _ w r ((ENNReal.coe_le_coe.2 (hr.trans hs.2)).trans_lt ht)
  have hsU : (s : ℝ≥0∞) ≤ ContinuousPath.exitTime U w := by
    refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ≥0, r ≤ s ∧ w r ∉ U := by
      by_contra hcon
      push Not at hcon
      refine absurd hlt (not_lt.2 (le_sInf ?_))
      rintro _ ⟨r, rfl, hr⟩
      exact ENNReal.coe_le_coe.2 (le_of_not_ge fun h' ↦ hr (hcon r h'))
    exact hr2 (hVU k hk1 h (hV r hr1))
  have hst : stoppedTime U s w = s := by
    rw [stoppedTime, min_eq_left hsU, ENNReal.toNNReal_coe]
  rw [pathIncrement, hst]
  exact hosc k hk1 h _ (hV s le_rfl) _ (hV 0 zero_le)

/-- Minkowski's inequality for finitely many nonnegative functions. -/
theorem ljupB_Lp_sum_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ} (hp : 1 ≤ p)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ a, (∑ i ∈ s, f i a) ^ p ∂μ) ^ (1 / p) ≤ ∑ i ∈ s, (∫⁻ a, f i a ^ p ∂μ) ^ (1 / p) := by
  have h := eLpNorm'_sum_le (μ := μ) (s := s) (f := f)
    (fun i hi ↦ (hf i hi).aestronglyMeasurable) hp
  simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, Finset.sum_apply] using h

/-- **The Gaussian series** (`sections/09-path.tex:141`):
`∑_k 3^k e^{-c 9^k / p} ≤ ¾ (π p / c)^{1/2}`. -/
theorem ljupB_sum_three_pow_le {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (s : Finset ℕ) :
    ∑ k ∈ s, (3 : ℝ) ^ k * Real.exp (-(c * (9 : ℝ) ^ k / p)) ≤
      3 / 4 * Real.sqrt (Real.pi * p / c) := by
  set f : ℝ → ℝ := fun x ↦ Real.exp (-(c / p) * x ^ 2) with hf
  have hcp : 0 < c / p := div_pos hc hp
  have hfc : Continuous f := by fun_prop
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  refine (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ by positivity).trans ?_
  set a : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ k / 3 with ha
  have hterm : ∀ k : ℕ, (3 : ℝ) ^ k * Real.exp (-(c * (9 : ℝ) ^ k / p)) ≤
      3 / 2 * ∫ x in a k..a (k + 1), f x := by
    intro k
    have h1 : a (k + 1) = (3 : ℝ) ^ k := by simp only [ha, pow_succ]; ring
    have hle : a k ≤ a (k + 1) := by
      rw [h1]; simp only [ha]
      linarith [pow_pos (show (0 : ℝ) < 3 by norm_num) k]
    have h9 : f ((3 : ℝ) ^ k) = Real.exp (-(c * (9 : ℝ) ^ k / p)) := by
      simp only [hf]
      rw [← pow_mul, mul_comm k, pow_mul]
      congr 1
      norm_num
      ring
    have hmono := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume)
      (c := f ((3 : ℝ) ^ k))) (hfc.intervalIntegrable _ _) fun x hx ↦ by
        have hx0 : 0 ≤ x := le_trans (by positivity : (0 : ℝ) ≤ a k) hx.1
        simp only [hf]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (by linarith))
        exact pow_le_pow_left₀ hx0 (h1 ▸ hx.2) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, h9, h1] at hmono
    rw [h1]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmono (by norm_num))
    simp only [ha]
    ring
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals
    fun k _ ↦ hfc.intervalIntegrable _ _]
  have haN : a 0 ≤ a N := by
    simp only [ha, pow_zero]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num)
  have hint : IntegrableOn f (Set.Ioi 0) := (integrable_exp_neg_mul_sq hcp).integrableOn
  have hsub : ∫ x in a 0..a N, f x ≤ ∫ x in Set.Ioi 0, f x := by
    rw [intervalIntegral.integral_of_le haN]
    refine setIntegral_mono_set hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (ae_of_all _ fun x hx ↦ ?_)
    exact lt_trans (by simp only [ha]; positivity) hx.1
  rw [integral_gaussian_Ioi] at hsub
  refine (mul_le_mul_of_nonneg_left hsub (by norm_num)).trans (le_of_eq ?_)
  rw [div_div_eq_mul_div]
  ring

end LagrangianIntermittency.PathMoments
