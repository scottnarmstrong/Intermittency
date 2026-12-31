module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Weights and cutoff thresholds in the moment estimate -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root

/-- Multiplication by a deterministic finite or extended nonnegative constant in a finite moment. -/
theorem rootMoment_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {q : ℝ} (hq : 0 < q) (a : ℝ≥0∞) :
    eLpNorm (fun ω ↦ a * X ω) (ENNReal.ofReal q) μ = a * eLpNorm X (ENNReal.ofReal q) μ := by
  have hp : ENNReal.ofReal q ≠ 0 := by simp [hq]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun ω ↦ a * X ω) hp ENNReal.ofReal_ne_top
    (measurable_const.mul hX).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp ENNReal.ofReal_ne_top hX.aestronglyMeasurable]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hq.le, one_div]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul _ (hX.pow_const q), ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le),
    ENNReal.rpow_rpow_inv hq.ne']

/-- The accuracy used for a shell cutoff sufficiently below the observation scale meets
all hypotheses of the response tail at 07:253. -/
theorem rootMoment_far_accuracy {Chom A γ t : ℝ} (hChom : 0 < Chom) (hA : 0 < A)
    (hγA : A * γ ≤ 1 / 2) (ht : Chom * Real.log 2 ≤ t) :
    let cH := (2 * Chom * Real.log 3)⁻¹
    let ε := max ((3 : ℝ) ^ (-2 * cH * t)) (A * γ)
    ε ∈ Set.Ioc 0 (1 / 2) ∧ γ ≤ ε / A ∧ Chom * |Real.log ε| ≤ t := by
  dsimp only
  set ε₀ := (3 : ℝ) ^ (-2 * (2 * Chom * Real.log 3)⁻¹ * t) with heps
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have he : ε₀ = Real.exp (-(t / Chom)) := by
    rw [heps, Real.rpow_def_of_pos three_pos]
    congr 1
    field_simp
  have he0 : 0 < ε₀ := he ▸ Real.exp_pos _
  have he2 : ε₀ ≤ 1 / 2 := by
    rw [he, show (1 / 2 : ℝ) = Real.exp (-(Real.log 2)) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], Real.exp_le_exp]
    exact neg_le_neg ((le_div_iff₀ hChom).2 (by simpa only [mul_comm] using ht))
  have hε0 : 0 < max ε₀ (A * γ) := lt_max_of_lt_left he0
  have hε2 := max_le he2 hγA
  refine ⟨⟨hε0, hε2⟩, (le_div_iff₀ hA).2 ?_, ?_⟩
  · rw [mul_comm]
    exact le_max_right _ _
  · rw [abs_of_nonpos (Real.log_nonpos hε0.le (hε2.trans (by norm_num)))]
    calc
      _ ≤ Chom * -(Real.log ε₀) :=
        mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log he0 (le_max_left _ _))) hChom.le
      _ = t := by rw [he, Real.log_exp, neg_neg, mul_div_cancel₀ _ hChom.ne']

/-- The weighted product of the observation discount and the cutoff discount uses
the smaller of the two exponents. -/
theorem rootMoment_far_discount {s cH : ℝ} {n t : ℕ} (hn : n ≤ t) :
    (3 : ℝ) ^ (-(2 * s) * n) * (3 : ℝ) ^ (-2 * cH * ((t : ℝ) - n)) ≤
      (3 : ℝ) ^ (-2 * min s cH * t) := by
  rw [← Real.rpow_add three_pos]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left s cH) (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right s cH)
    (sub_nonneg.mpr (Nat.cast_le.mpr hn : (n : ℝ) ≤ t))
  linarith only [h₁, h₂]

/-- With s bounded below by s₀, the weighted order factor is summable uniformly in s. -/
theorem rootMoment_weight_sum_le (d : ℕ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {s q : ℝ}, s₀ ≤ s → 1 ≤ q → ∀ t : ℕ,
      ∑ n ∈ Finset.range t, (3 : ℝ) ^ (-(2 * s) * n) * (q + d * n) ≤ B * q := by
  let θ := (3 : ℝ) ^ (-(2 * s₀))
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs₀])
  let f (n : ℕ) := θ ^ n * (1 + (d : ℝ) * n)
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ by dsimp only [f]; positivity
  have hf : Summable f := by
    have hg := summable_geometric_of_lt_one hθ0 hθ1
    have hn := (hasSum_coe_mul_geometric_of_norm_lt_one (show ‖θ‖ < 1 by
      rwa [Real.norm_of_nonneg hθ0])).summable
    exact (hg.add (hn.mul_left (d : ℝ))).congr fun n ↦ by
      change θ ^ n + (d : ℝ) * (n * θ ^ n) = θ ^ n * (1 + (d : ℝ) * n)
      ring
  refine ⟨∑' n, f n, tsum_nonneg hf0, fun {s q} hs hq t ↦ ?_⟩
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  calc
    _ ≤ ∑ n ∈ Finset.range t, f n * q := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      dsimp only [f, θ]
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul three_pos.le, mul_assoc]
      apply mul_le_mul
      · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by linarith only [hs]) (Nat.cast_nonneg _))
      · have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ (d : ℝ) * n by positivity)
        nlinarith only [h]
      · positivity
      · positivity
    _ = (∑ n ∈ Finset.range t, f n) * q := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hf.sum_le_tsum _ fun n _ ↦ hf0 n) hq0

end AnomalousScaling.Root
