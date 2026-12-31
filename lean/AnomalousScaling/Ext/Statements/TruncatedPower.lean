module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Truncated powers and duality of `L^p`

For `1 < p < ∞`, `1/p + 1/q = 1`, the function `sgn(t) min(|t|, M)^{p-1}` of `u` is bounded, its norm
in `L^q` is `(⨍ min(|u|, M)^p)^{1/q}`, and its pairing with `u` is at least `⨍ min(|u|, M)^p`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling

/-- The function `sgn(t) min(|t|, M)^{p-1}`. -/
@[expose] noncomputable def truncatedPower (p M t : ℝ) : ℝ :=
  t / |t| * min |t| M ^ (p - 1)

theorem measurable_truncatedPower (p M : ℝ) : Measurable (truncatedPower p M) := by
  unfold truncatedPower
  fun_prop

theorem abs_truncatedPower {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M) (t : ℝ) :
    |truncatedPower p M t| = min |t| M ^ (p - 1) := by
  have h0 : 0 ≤ min |t| M := le_min (abs_nonneg t) hM
  rw [truncatedPower, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0 _), abs_div, abs_abs]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [abs_zero, min_eq_left hM, Real.zero_rpow (by linarith), mul_zero]
  · rw [div_self (abs_pos.2 ht).ne', one_mul]

theorem abs_truncatedPower_le {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M) (t : ℝ) :
    |truncatedPower p M t| ≤ M ^ (p - 1) := by
  rw [abs_truncatedPower hp hM]
  exact Real.rpow_le_rpow (le_min (abs_nonneg t) hM) (min_le_right _ _) (by linarith)

theorem enorm_truncatedPower_rpow {p q M : ℝ} (hpq : p.HolderConjugate q) (hM : 0 ≤ M) (t : ℝ) :
    ‖truncatedPower p M t‖ₑ ^ q = ENNReal.ofReal (min |t| M) ^ p := by
  have h0 : 0 ≤ min |t| M := le_min (abs_nonneg t) hM
  rw [Real.enorm_eq_ofReal_abs, abs_truncatedPower hpq.lt hM,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h0 _) hpq.symm.nonneg,
    ENNReal.ofReal_rpow_of_nonneg h0 hpq.nonneg, ← Real.rpow_mul h0, hpq.sub_one_mul_conj]

theorem rpow_min_le_truncatedPower_mul {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M) (t : ℝ) :
    min |t| M ^ p ≤ truncatedPower p M t * t := by
  have h0 : 0 ≤ min |t| M := le_min (abs_nonneg t) hM
  rcases eq_or_ne t 0 with rfl | ht
  · rw [abs_zero, min_eq_left hM, Real.zero_rpow (by linarith), mul_zero]
  · have h1 : truncatedPower p M t * t = min |t| M ^ (p - 1) * |t| := by
      have h2 : t / |t| * t = |t| := by
        rw [div_mul_eq_mul_div, ← abs_mul_abs_self t, mul_div_assoc, div_self (abs_pos.2 ht).ne',
          mul_one]
      calc _ = min |t| M ^ (p - 1) * (t / |t| * t) := by
            rw [truncatedPower]
            ring
        _ = _ := by rw [h2]
    have h3 : min |t| M ^ p = min |t| M ^ (p - 1) * min |t| M := by
      conv_lhs => rw [← sub_add_cancel p 1]
      rw [Real.rpow_add_one' h0 (by linarith)]
    rw [h1, h3]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg h0 _)

/-- Division by a power: `J ≤ B J^{1/q}` gives `J^{1/p} ≤ B`. -/
theorem rpow_inv_le_of_le_mul_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {J B : ℝ≥0∞}
    (hJ : J ≠ ∞) (h : J ≤ B * J ^ q⁻¹) : J ^ p⁻¹ ≤ B := by
  rcases eq_or_ne J 0 with rfl | h0
  · rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hpq.pos)]
    exact bot_le
  have hq : J ^ q⁻¹ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hJ).ne'
  have hq' : J ^ q⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hpq.symm.nonneg) hJ
  refine (ENNReal.mul_le_mul_iff_left hq hq').1 ?_
  rwa [← ENNReal.rpow_add _ _ h0 hJ, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]

/-- Duality for a bounded function: its norm in `L^q` is controlled by its pairing with the bounded
functions in the unit ball of `L^p`. -/
theorem eLpNorm_le_of_abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p q : ℝ} (hpq : p.HolderConjugate q) {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f μ) (hfM : ∀ x, |f x| ≤ M) {B : ℝ≥0∞}
    (h : ∀ z : α → ℝ, AEStronglyMeasurable z μ → (∀ x, |z x| ≤ M ^ (q - 1)) →
      ENNReal.ofReal |∫ x, f x * z x ∂μ| ≤ B * eLpNorm z (ENNReal.ofReal p) μ) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ B := by
  set z : α → ℝ := fun x ↦ truncatedPower q M (f x)
  have hzm : AEStronglyMeasurable z μ :=
    ((measurable_truncatedPower q M).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have hzM : ∀ x, |z x| ≤ M ^ (q - 1) := fun x ↦ abs_truncatedPower_le hpq.symm.lt hM _
  set J := ∫⁻ x, ‖f x‖ₑ ^ q ∂μ with hJ
  have hmin : ∀ x, min |f x| M = |f x| := fun x ↦ min_eq_left (hfM x)
  have hz : eLpNorm z (ENNReal.ofReal p) μ = J ^ p⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hpq.pos).ne'
      ENNReal.ofReal_ne_top hzm, ENNReal.toReal_ofReal hpq.nonneg, one_div]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [enorm_truncatedPower_rpow hpq.symm hM, hmin, Real.enorm_eq_ofReal_abs]
  have hfJ : eLpNorm f (ENNReal.ofReal q) μ = J ^ q⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hpq.symm.nonneg, one_div]
  have hJtop : J ≠ ∞ := by
    have h1 : MemLp f (ENNReal.ofReal q) μ :=
      MemLp.of_bound hf M (Filter.Eventually.of_forall hfM)
    have h2 := h1.eLpNorm_ne_top
    rw [hfJ] at h2
    intro h3
    rw [h3, ENNReal.top_rpow_of_pos (inv_pos.2 hpq.symm.pos)] at h2
    exact h2 rfl
  rw [hfJ]
  refine rpow_inv_le_of_le_mul_rpow hpq.symm hJtop ?_
  rw [← hz]
  refine le_trans ?_ (h z hzm hzM)
  have hint : Integrable (fun x ↦ f x * z x) μ :=
    Integrable.of_bound (hf.mul hzm) (M * M ^ (q - 1)) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hfM x) (hzM x) (abs_nonneg _) hM)
  have hpos : ∀ x, |f x| ^ q ≤ f x * z x := fun x ↦ by
    have := rpow_min_le_truncatedPower_mul hpq.symm.lt hM (f x)
    rwa [hmin, mul_comm] at this
  have h0 : ∀ x, 0 ≤ f x * z x := fun x ↦ (Real.rpow_nonneg (abs_nonneg _) _).trans (hpos x)
  rw [abs_of_nonneg (integral_nonneg h0), ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall h0)]
  refine lintegral_mono fun x ↦ ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpq.symm.nonneg]
  exact ENNReal.ofReal_le_ofReal (hpos x)

/-- Hölder's inequality for the mean of integrals over a finite family. -/
theorem ofReal_abs_mean_integral_mul_le {α ι : Type*} [MeasurableSpace α] (D : Finset ι)
    (ν : ι → Measure α) {p q : ℝ} (hpq : p.HolderConjugate q) (g y : ι → α → ℝ)
    (hg : ∀ i ∈ D, AEStronglyMeasurable (g i) (ν i))
    (hy : ∀ i ∈ D, AEStronglyMeasurable (y i) (ν i)) :
    ENNReal.ofReal |(D.card : ℝ)⁻¹ * ∑ i ∈ D, ∫ x, g i x * y i x ∂ν i| ≤
      ((D.card : ℝ≥0∞)⁻¹ * ∑ i ∈ D, ∫⁻ x, ‖g i x‖ₑ ^ q ∂ν i) ^ q⁻¹ *
        ((D.card : ℝ≥0∞)⁻¹ * ∑ i ∈ D, ∫⁻ x, ‖y i x‖ₑ ^ p ∂ν i) ^ p⁻¹ := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  have hc : (0 : ℝ) < D.card := Nat.cast_pos.2 (Finset.card_pos.2 hD)
  have hc0 : (D.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hD).ne'
  have h1 : ∀ i ∈ D, ‖∫ x, g i x * y i x ∂ν i‖ₑ ≤
      (∫⁻ x, ‖g i x‖ₑ ^ q ∂ν i) ^ q⁻¹ * (∫⁻ x, ‖y i x‖ₑ ^ p ∂ν i) ^ p⁻¹ := fun i hi ↦ by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [enorm_mul]
    simpa only [one_div, Pi.mul_apply] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (ν i) hpq.symm (hg i hi).enorm (hy i hi).enorm
  rw [← Real.enorm_eq_ofReal_abs, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.2 hc.le),
    ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
  refine (mul_le_mul_right ((enorm_sum_le _ _).trans (Finset.sum_le_sum h1)) _).trans ?_
  refine (mul_le_mul_right (ENNReal.inner_le_Lp_mul_Lq D _ _ hpq.symm) _).trans ?_
  simp only [ENNReal.rpow_inv_rpow hpq.ne_zero, ENNReal.rpow_inv_rpow hpq.symm.ne_zero, one_div]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hpq.symm.nonneg),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hpq.nonneg)]
  refine le_of_eq ?_
  have h2 : ((D.card : ℝ≥0∞)⁻¹) ^ q⁻¹ * ((D.card : ℝ≥0∞)⁻¹) ^ p⁻¹ = (D.card : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.2 hc0), hpq.symm.inv_add_inv_eq_one, ENNReal.rpow_one]
  conv_lhs => rw [← h2]
  ring

end AnomalousScaling
