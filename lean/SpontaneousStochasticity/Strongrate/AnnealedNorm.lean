module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Extended-norm identities for annealed squared estimates -/

public section

namespace SpontaneousStochasticity.Strongrate

open MeasureTheory Filter
open scoped ENNReal BigOperators

/-- The annealed square integral equals the square of the extended norm. -/
private theorem strongrate_eLpNorm_two_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P ^ 2 = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast]
  norm_num only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

/-- Passing from the `8d` moment to the second moment costs no factor
under the probability law. -/
theorem strongrate_eLpNorm_two_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ}
    {d : ℕ} (hd : 2 ≤ d) :
    eLpNorm f 2 P ≤ eLpNorm f (8 * (d : ℝ≥0∞)) P := by
  apply eLpNorm_le_eLpNorm_of_exponent_le
  have hd' : (2 : ℝ≥0∞) ≤ d := by exact_mod_cast hd
  calc
    (2 : ℝ≥0∞) ≤ d := hd'
    _ ≤ 8 * (d : ℝ≥0∞) := le_mul_of_one_le_left zero_le (by norm_num)

/-- A bound on the extended integral of a square gives the corresponding norm
bound. -/
theorem strongrate_eLpNorm_two_le_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {A : ℝ} (hA : 0 ≤ A)
    (h : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P) ≤ ENNReal.ofReal (A ^ 2)) :
    eLpNorm f 2 P ≤ ENNReal.ofReal A := by
  rw [← strongrate_eLpNorm_two_sq hf, ENNReal.ofReal_pow hA] at h
  have hh := ENNReal.rpow_le_rpow_iff (x := eLpNorm f 2 P) (y := ENNReal.ofReal A)
    (by norm_num : 0 < (2 : ℝ))
  rw [ENNReal.rpow_ofNat, ENNReal.rpow_ofNat] at hh
  exact hh.mp h

/-- Integrate a pointwise sum of a square and finitely many pairing errors.
The constants can be factored out in the extended integral. -/
theorem strongrate_lintegral_sq_le_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Finset ι} {f H : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hH : Measurable H) {e : ι → Ω → ℝ} (he : ∀ i ∈ S, AEMeasurable (e i) P)
    (hn : ∀ᵐ x ∂P, ∀ i ∈ S, 0 ≤ e i x)
    (h : ∀ᵐ x ∂P, f x ^ 2 ≤ a * H x ^ 2 + b * ∑ i ∈ S, e i x) :
    (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P) ≤
      ENNReal.ofReal a * eLpNorm H 2 P ^ 2 +
        ENNReal.ofReal b * ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (e i x) ∂P := by
  classical
  have hm : AEMeasurable (fun x => ENNReal.ofReal a * ENNReal.ofReal (H x ^ 2)) P :=
    (measurable_const.mul (hH.pow_const 2).ennreal_ofReal).aemeasurable
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (H x ^ 2) +
        ENNReal.ofReal b * ∑ i ∈ S, ENNReal.ofReal (e i x) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [h, hn] with x hx hxn
      refine (ENNReal.ofReal_le_ofReal hx).trans_eq ?_
      rw [ENNReal.ofReal_add (mul_nonneg ha (sq_nonneg _))
        (mul_nonneg hb (Finset.sum_nonneg hxn)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
        ENNReal.ofReal_sum_of_nonneg hxn]
    _ = _ := by
      rw [lintegral_add_left' hm, lintegral_const_mul _ (hH.pow_const 2).ennreal_ofReal,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum' _ (fun i hi => (he i hi).ennreal_ofReal),
        strongrate_eLpNorm_two_sq hH.aestronglyMeasurable]

end SpontaneousStochasticity.Strongrate
