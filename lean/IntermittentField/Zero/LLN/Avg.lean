module

public import IntermittentField.Zero.LLN.Mix
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Cell averages against the mixture (09:6)

For a finite nonempty set `T` of cells, the `L²(P)` distance of two cell averages is at most the
`L²` distance of the arrays on `zllnMix T P` (Jensen, `zlln_eLpNorm_sub_le`), and a bounded
conditional `L²` deviation from a constant bounds the first moment of a nonnegative array on the
mixture (`zlln_lintegral_le_of_condL2`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IntermittentField

variable {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]

private lemma enorm_sq_eq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma inv_card_eq (T : Finset ι) (hT : T.Nonempty) :
    (T.card : ℝ≥0∞)⁻¹ = ENNReal.ofReal (T.card : ℝ)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hT.card_pos), ENNReal.ofReal_natCast]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Jensen for the square of an average over `T`. -/
private lemma enorm_sq_avg_le (T : Finset ι) (hT : T.Nonempty) (d : ι → ℝ) :
    ‖(∑ y ∈ T, d y) / T.card‖ₑ ^ 2 ≤ (T.card : ℝ≥0∞)⁻¹ * ∑ y ∈ T, ‖d y‖ₑ ^ 2 := by
  have hn : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
  simp_rw [enorm_sq_eq]
  rw [inv_card_eq T hT, ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ sq_nonneg (d y),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := sq_sum_le_card_mul_sum_sq (s := T) (f := d)
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc (∑ y ∈ T, d y) ^ 2 ≤ T.card * ∑ y ∈ T, d y ^ 2 := h
    _ = _ := by field_simp

/-- **Jensen** (09:6): the `L²(P)` distance of two cell averages is at most the `L²` distance of the
arrays on the mixture. -/
theorem zlln_eLpNorm_sub_le (T : Finset ι) (hT : T.Nonempty) (P : Measure Ω) (a b : ι → Ω → ℝ)
    (ha : ∀ y ∈ T, AEMeasurable (a y) P) (hb : ∀ y ∈ T, AEMeasurable (b y) P) :
    eLpNorm (fun ω ↦ (∑ y ∈ T, a y ω) / T.card - (∑ y ∈ T, b y ω) / T.card) 2 P ≤
      (∫⁻ p, ‖a p.1 p.2 - b p.1 p.2‖ₑ ^ 2 ∂zllnMix T P) ^ (1 / 2 : ℝ) := by
  have hF : AEMeasurable (fun ω ↦ (∑ y ∈ T, a y ω) / T.card - (∑ y ∈ T, b y ω) / T.card) P :=
    ((Finset.aemeasurable_fun_sum T ha).div_const _).sub ((Finset.aemeasurable_fun_sum T hb).div_const _)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  gcongr
  rw [zllnMix_lintegral]
  have hc : (T.card : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simpa using hT.card_pos.ne')
  calc ∫⁻ ω, ‖(∑ y ∈ T, a y ω) / T.card - (∑ y ∈ T, b y ω) / T.card‖ₑ ^ (2 : ℝ) ∂P
      ≤ ∫⁻ ω, (T.card : ℝ≥0∞)⁻¹ * ∑ y ∈ T, ‖a y ω - b y ω‖ₑ ^ 2 ∂P := lintegral_mono fun ω ↦ by
        have := enorm_sq_avg_le T hT (fun y ↦ a y ω - b y ω)
        rw [ENNReal.rpow_two, ← sub_div]
        simpa only [Finset.sum_sub_distrib] using this
    _ = _ := by
        rw [lintegral_const_mul' _ _ hc, lintegral_finsetSum' T (f := fun y ω ↦ ‖a y ω - b y ω‖ₑ ^ 2)
          fun y hy ↦ ((ha y hy).sub (hb y hy)).enorm.pow_const 2]

/-- **First moment on the mixture** (09:6): if a nonnegative array has cell averages within `1` of
a constant `c` in `L²(P)`, its first moment on the mixture is at most `|c| + 1`. -/
theorem zlln_lintegral_le_of_condL2 (T : Finset ι) (hT : T.Nonempty) (P : Measure Ω)
    [IsProbabilityMeasure P] (f : ι → Ω → ℝ) (hf : ∀ y ∈ T, AEMeasurable (f y) P)
    (hf0 : ∀ y ω, 0 ≤ f y ω) (c : ℝ)
    (h : eLpNorm (fun ω ↦ (∑ y ∈ T, f y ω) / T.card - c) 2 P ≤ 1) :
    ∫⁻ p, ENNReal.ofReal (f p.1 p.2) ∂zllnMix T P ≤ ENNReal.ofReal |c| + 1 := by
  have hn : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
  have hc : (T.card : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simpa using hT.card_pos.ne')
  have hm : AEMeasurable (fun ω ↦ (∑ y ∈ T, f y ω) / T.card - c) P :=
    ((Finset.aemeasurable_fun_sum T hf).div_const _).sub_const _
  rw [zllnMix_lintegral, ← lintegral_finsetSum' _ fun y hy ↦ (hf y hy).ennreal_ofReal,
    ← lintegral_const_mul' _ _ hc]
  calc ∫⁻ ω, (T.card : ℝ≥0∞)⁻¹ * ∑ y ∈ T, ENNReal.ofReal (f y ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal |c| + ‖(∑ y ∈ T, f y ω) / T.card - c‖ₑ) ∂P := lintegral_mono fun ω ↦ by
        rw [inv_card_eq T hT, ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hf0 y ω,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le), Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (∑ y ∈ T, f y ω) / T.card ≤ |c| + |(∑ y ∈ T, f y ω) / T.card - c| := by
          linarith [le_abs_self c, neg_abs_le c, le_abs_self ((∑ y ∈ T, f y ω) / T.card - c),
            abs_sub_abs_le_abs_sub ((∑ y ∈ T, f y ω) / T.card) c, le_abs_self ((∑ y ∈ T, f y ω) / T.card)]
        rwa [← div_eq_inv_mul]
    _ = ENNReal.ofReal |c| + ∫⁻ ω, ‖(∑ y ∈ T, f y ω) / T.card - c‖ₑ ∂P := by
        rw [lintegral_add_left measurable_const]; simp
    _ ≤ _ := by
        gcongr
        rw [← eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
        exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans h

end IntermittentField
