module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Moment estimates for finite meshes

A finite maximum is bounded by the sum of the powers of its entries. For
the maximum of the L² increments, combining this estimate with the
deterministic viscosity bound saves a summable power of the mesh width.
-/

public section

namespace SpontaneousStochasticity.Closed

open MeasureTheory
open scoped ENNReal BigOperators

variable {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]

private theorem closed_lintegral_le_moment (f : S → ℝ≥0∞) (hf : AEMeasurable f P)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ j, f j ∂P) ≤ (∫⁻ j, f j ^ p ∂P) ^ p⁻¹ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  simpa only [Pi.mul_apply, Pi.one_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    measure_univ, one_div] using
    (ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.HolderConjugate.conjExponent hp)
      hf (g := fun _ => 1) aemeasurable_const)

/-- The first moment of the maximum of a finite mesh is bounded by the
cardinality to the reciprocal power times a common moment bound. -/
theorem closed_lintegral_finSup_le_moment {ι : Type*} [Fintype ι]
    (f : ι → S → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) P) {p : ℝ} (hp : 1 ≤ p)
    (C : ℝ≥0∞) (hC : ∀ i, (∫⁻ j, f i j ^ p ∂P) ^ p⁻¹ ≤ C) :
    (∫⁻ j, ⨆ i, f i j ∂P) ≤ (Fintype.card ι : ℝ≥0∞) ^ p⁻¹ * C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm : AEMeasurable (fun j => ⨆ i, f i j) P := by
    simpa only [← iSup_apply] using (AEMeasurable.iSup hf)
  apply (closed_lintegral_le_moment P _ hm hp).trans
  have hpoint (j : S) : (⨆ i, f i j) ^ p ≤ ∑ i, f i j ^ p := by
    rw [← ENNReal.le_rpow_inv_iff hp0]
    apply iSup_le
    intro i
    rw [ENNReal.le_rpow_inv_iff hp0]
    exact Finset.single_le_sum (f := fun i => f i j ^ p) (fun _ _ => zero_le) (Finset.mem_univ i)
  have hsum : (∫⁻ j, (⨆ i, f i j) ^ p ∂P) ≤ (Fintype.card ι : ℝ≥0∞) * C ^ p := by
    apply (lintegral_mono hpoint).trans
    rw [lintegral_finsetSum' _ (fun i _ => (hf i).pow_const p)]
    calc
      _ ≤ ∑ _i : ι, C ^ p := Finset.sum_le_sum (fun i _ =>
        (ENNReal.rpow_inv_le_iff hp0).mp (hC i))
      _ = _ := by simp
  exact (ENNReal.rpow_le_rpow hsum (inv_nonneg.mpr hp0.le)).trans_eq (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le),
      ENNReal.rpow_rpow_inv hp0.ne'])

/-- Geometric interpolation of the deterministic and annealed bounds in
the mesh estimate at 07-exits.tex:353. -/
theorem closed_mesh_l2_decay (A C D a : ℝ≥0∞) (κ : ℝ) (r : ℕ)
    (hdet : A ≤ D * (2 : ℝ≥0∞) ^ (-(r : ℝ)))
    (hmom : A ≤ C * (2 : ℝ≥0∞) ^ ((r : ℝ) / 2) * a ^ κ) :
    A ≤ (D * C) ^ (1 / 2 : ℝ) * (2 : ℝ≥0∞) ^ (-(r : ℝ) / 4) * a ^ (κ / 2) := by
  have h := ENNReal.rpow_le_rpow (mul_le_mul' hdet hmom)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [← pow_two A, ← ENNReal.rpow_two, one_div,
    ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)] at h
  have he : D * (2 : ℝ≥0∞) ^ (-(r : ℝ)) * (C * (2 : ℝ≥0∞) ^ ((r : ℝ) / 2) * a ^ κ) =
      (D * C * (2 : ℝ≥0∞) ^ (-(r : ℝ) + (r : ℝ) / 2)) * a ^ κ := by
    rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    ac_rfl
  rw [he] at h
  have hh : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ hh, ENNReal.mul_rpow_of_nonneg (D * C) _ hh,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h
  have he₁ : (-(r : ℝ) + (r : ℝ) / 2) * (2 : ℝ)⁻¹ = -(r : ℝ) / 4 := by ring
  have he₂ : κ * (2 : ℝ)⁻¹ = κ / 2 := by ring
  simpa only [one_div, he₁, he₂] using h

omit [IsProbabilityMeasure P] in
/-- Hölder in probability with the interpolation weights θ and 1 − θ. -/
theorem closed_lintegral_interp_le (A B : S → ℝ≥0∞) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    (∫⁻ j, A j ^ θ * B j ^ (1 - θ) ∂P) ≤
      (∫⁻ j, A j ∂P) ^ θ * (∫⁻ j, B j ∂P) ^ (1 - θ) := by
  simpa only [Pi.mul_apply, one_div, inv_inv,
    ENNReal.rpow_rpow_inv hθ.ne', ENNReal.rpow_rpow_inv (sub_pos.mpr hθ').ne'] using
    (ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.HolderConjugate.inv_one_sub_inv hθ hθ')
      (hA.pow_const θ) (hB.pow_const (1 - θ)))

end SpontaneousStochasticity.Closed
