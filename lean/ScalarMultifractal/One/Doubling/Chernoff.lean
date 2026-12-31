module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Basic

/-! # The number of good copies (Section 14.1, Step 6b)

Source: `sections/14b-one.tex:172-184`. Of `T` independent events of probability at least `9/40`, at
least `T/6` occur, except with probability `e^{-T/200}` (Chernoff). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ScalarMultifractal.One.Doubling

open Classical in
/-- **Chernoff's bound** for the number of independent events of probability at least `9/40`. -/
theorem measure_card_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ} {F : Fin T → Set Ω} (hF : ∀ t, MeasurableSet (F t)) (hind : iIndepSet F μ)
    (hp : ∀ t, 9 / 40 ≤ μ.real (F t)) :
    μ {ω | 6 * (Finset.univ.filter fun t ↦ ω ∈ F t).card < T} ≤
      ENNReal.ofReal (Real.exp (-((T : ℝ) / 200))) := by
  let X (t : Fin T) : Ω → ℝ := (F t).indicator 1
  have hXm (t : Fin T) : Measurable (X t) := measurable_one.indicator (hF t)
  have hsum (ω : Ω) : (∑ t, X t) ω = (Finset.univ.filter fun t ↦ ω ∈ F t).card := by
    simp only [Finset.sum_apply, X, Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
  have hmgf (t : Fin T) : mgf (X t) μ (-(3 / 8)) ≤ Real.exp (-(27 / 400)) := by
    have h1 : (fun ω ↦ Real.exp (-(3 / 8) * X t ω)) =
        fun ω ↦ 1 + (F t).indicator (fun _ ↦ Real.exp (-(3 / 8)) - 1) ω := by
      funext ω
      by_cases h : ω ∈ F t <;> simp [X, h]
    have he : Real.exp (-(3 / 8)) ≤ 69 / 100 := by
      have h2 : Real.exp (-(3 / 8)) ^ 8 = Real.exp (-1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 3
      refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by norm_num) ?_
      rw [h2]
      exact h3.trans (by norm_num)
    rw [mgf, h1, integral_add (integrable_const _) ((integrable_const _).indicator (hF t)),
      integral_indicator_const _ (hF t)]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [hp t]
  have hindX : iIndepFun X μ := hind.iIndepFun_indicator
  have h1 := measure_le_le_exp_mul_mgf (μ := μ) (X := ∑ t, X t) ((T : ℝ) / 6) (t := -(3 / 8))
    (by norm_num) (by
      have hm : Measurable (∑ t, X t) := by
        rw [show ∑ t, X t = fun ω ↦ ∑ t, X t ω from funext fun ω ↦ Finset.sum_apply ω _ _]
        exact Finset.univ.measurable_sum fun t _ ↦ hXm t
      refine Integrable.of_bound (C := 1) (hm.const_mul _).exp.aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, hsum]
      have : (0 : ℝ) ≤ (Finset.univ.filter fun t ↦ ω ∈ F t).card := Nat.cast_nonneg _
      linarith)
  rw [hindX.mgf_sum hXm] at h1
  have h2 : ∏ t, mgf (X t) μ (-(3 / 8)) ≤ Real.exp (-(27 / 400)) ^ T := by
    refine (Finset.prod_le_prod₀ (fun t _ ↦ mgf_nonneg) fun t _ ↦ hmgf t).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : Real.exp (-(-(3 / 8)) * ((T : ℝ) / 6)) * Real.exp (-(27 / 400)) ^ T =
      Real.exp (-((T : ℝ) / 200)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono fun ω hω ↦ ?_)
    ((h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)).trans_eq h3))
  change (∑ t, X t) ω ≤ T / 6
  have : (6 : ℝ) * (Finset.univ.filter fun t ↦ ω ∈ F t).card < T := by exact_mod_cast hω
  rw [hsum]
  linarith

end ScalarMultifractal.One.Doubling
