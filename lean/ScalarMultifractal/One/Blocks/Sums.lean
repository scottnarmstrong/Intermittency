module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Counts, sums and exponentials

Facts without a model for the counts of the blocks (Sections 14.1 and 14.2): the number of the events which occur is
measurable, a sum of integrals is at most the integral of the sum, and the constants of the union bounds. -/

public section

open MeasureTheory
open scoped ENNReal

namespace ScalarMultifractal.One

/-- The number of the events which occur is measurable. -/
theorem measurable_card_filter {Ω ι : Type*} {m : MeasurableSpace Ω} (s : Finset ι) {E : ι → Set Ω}
    [∀ ω, DecidablePred fun i ↦ ω ∈ E i] (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    Measurable fun ω ↦ (s.filter fun i ↦ ω ∈ E i).card := by
  simp only [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i hi ↦ Measurable.ite (hE i hi) measurable_const measurable_const

/-- A sum over `Fin k` as a sum over the numbers below `k`, for counts. -/
theorem card_filter_fin (k : ℕ) (p : ℕ → Prop) [DecidablePred p] [DecidablePred fun j : Fin k ↦ p j] :
    (Finset.univ.filter fun j : Fin k ↦ p j).card = {j ∈ Finset.range k | p j}.card := by
  simp only [Finset.card_filter]
  convert Fin.sum_univ_eq_sum_range (fun j ↦ if p j then 1 else 0) k

/-- A sum of integrals is at most the integral of the sum, without measurability. -/
theorem sum_lintegral_le {Ω ι : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) (Z : Finset ι)
    (f : ι → Ω → ℝ≥0∞) : ∑ z ∈ Z, ∫⁻ ω, f z ω ∂μ ≤ ∫⁻ ω, ∑ z ∈ Z, f z ω ∂μ := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert z Z hz ih =>
    simp only [Finset.sum_insert hz]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

/-- The number `2 ^ k` of the subsets is absorbed by `n` factors `e^{-a}` if `k + b ≤ a n`. -/
theorem two_pow_mul_exp_pow_le {k n : ℕ} {a b : ℝ} (h : k + b ≤ a * n) :
    (2 : ℝ≥0∞) ^ k * ENNReal.ofReal (Real.exp (-a)) ^ n ≤ ENNReal.ofReal (Real.exp (-b)) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)]) k) (by positivity)).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith only [h])

/-- `1 + (e^λ - 1) = e^λ`, the base of the weights. -/
theorem one_add_exp_sub {lam : ℝ} (hlam : 0 ≤ lam) :
    1 + ENNReal.ofReal (Real.exp lam - 1) = ENNReal.ofReal (Real.exp lam) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 (Real.one_le_exp hlam)), add_sub_cancel]

end ScalarMultifractal.One
