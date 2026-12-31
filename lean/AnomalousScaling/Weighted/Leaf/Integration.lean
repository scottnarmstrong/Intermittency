module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Integrating the child averages

Minkowski in the shell law following the pointwise tiling and supremum
in the proof of AZ Lemma l.wt.leaf, 08:686–690.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

private theorem lintegral_finset_average {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ j ∈ s, AEMeasurable (f j) μ) :
    (∫⁻ ω, (∑ j ∈ s, f j ω) / (s.card : ℝ≥0∞) ∂μ) =
      (∑ j ∈ s, ∫⁻ ω, f j ω ∂μ) / (s.card : ℝ≥0∞) := by
  simp only [div_eq_mul_inv]
  have hm : AEMeasurable (fun ω ↦ ∑ j ∈ s, f j ω) μ := by
    have he : (fun ω ↦ ∑ j ∈ s, f j ω) = ∑ j ∈ s, f j :=
      funext fun ω ↦ (Finset.sum_apply ω s f).symm
    rw [he]
    exact Finset.aemeasurable_sum s hf
  rw [lintegral_mul_const'' _ hm, lintegral_finsetSum' s hf]

/-- Integrating a sum of two roots of child averages gives the roots of the
integrated averages, with the same coefficients. -/
theorem leaf_lintegral_le_of_child_averages {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (hs : s.Nonempty) {p : ℝ} (hp : 1 ≤ p)
    (C A B : ℝ≥0∞) (R : Ω → ℝ≥0∞) (f g : ι → Ω → ℝ≥0∞)
    (hf : ∀ j ∈ s, AEMeasurable (f j) μ) (hg : ∀ j ∈ s, AEMeasurable (g j) μ)
    (hR : ∀ᵐ ω ∂μ, R ω ^ (1 / p) ≤
      C * ((∑ j ∈ s, f j ω) / (s.card : ℝ≥0∞)) ^ (1 / p) +
        ((∑ j ∈ s, g j ω) / (s.card : ℝ≥0∞)) ^ (1 / p))
    (hfA : ∀ j ∈ s, (∫⁻ ω, f j ω ∂μ) ≤ A)
    (hgB : ∀ j ∈ s, (∫⁻ ω, g j ω ∂μ) ≤ B) :
    (∫⁻ ω, R ω ∂μ) ^ (1 / p) ≤ C * A ^ (1 / p) + B ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hi : 0 ≤ 1 / p := (one_div_pos.2 hp0).le
  have hip : 1 / p * p = 1 := one_div_mul_cancel hp0.ne'
  have hpi : p * (1 / p) = 1 := by rw [mul_comm, hip]
  let F : Ω → ℝ≥0∞ := fun ω ↦ (∑ j ∈ s, f j ω) / (s.card : ℝ≥0∞)
  let G : Ω → ℝ≥0∞ := fun ω ↦ (∑ j ∈ s, g j ω) / (s.card : ℝ≥0∞)
  have hF : AEMeasurable F μ := by
    simpa only [F, Finset.sum_apply] using (Finset.aemeasurable_sum s hf).div_const (s.card : ℝ≥0∞)
  have hG : AEMeasurable G μ := by
    simpa only [G, Finset.sum_apply] using (Finset.aemeasurable_sum s hg).div_const (s.card : ℝ≥0∞)
  have havg (v : ι → Ω → ℝ≥0∞) (hv : ∀ j ∈ s, AEMeasurable (v j) μ) (K : ℝ≥0∞)
      (hK : ∀ j ∈ s, (∫⁻ ω, v j ω ∂μ) ≤ K) :
      (∫⁻ ω, (∑ j ∈ s, v j ω) / (s.card : ℝ≥0∞) ∂μ) ≤ K := by
    have hc : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.2 hs)
    rw [lintegral_finset_average s v hv, div_eq_mul_inv]
    calc
      _ ≤ (∑ j ∈ s, K) * (s.card : ℝ≥0∞)⁻¹ :=
        mul_le_mul_left (Finset.sum_le_sum hK) _
      _ = K := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm (s.card : ℝ≥0∞) K, mul_assoc,
          ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), mul_one]
  let f₀ : Ω → ℝ≥0∞ := fun ω ↦ C * F ω ^ (1 / p)
  let g₀ : Ω → ℝ≥0∞ := fun ω ↦ G ω ^ (1 / p)
  have hbound : ∀ᵐ ω ∂μ, R ω ≤ (f₀ + g₀) ω ^ p := by
    filter_upwards [hR] with ω hω
    have H := ENNReal.rpow_le_rpow hω hp0.le
    rwa [← ENNReal.rpow_mul, hip, ENNReal.rpow_one] at H
  refine (ENNReal.rpow_le_rpow (lintegral_mono_ae hbound) hi).trans ?_
  refine (ENNReal.lintegral_Lp_add_le ((hF.pow_const _).const_mul _) (hG.pow_const _) hp).trans ?_
  change (∫⁻ ω, (C * F ω ^ (1 / p)) ^ p ∂μ) ^ (1 / p) +
      (∫⁻ ω, (G ω ^ (1 / p)) ^ p ∂μ) ^ (1 / p) ≤ _
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, hip, ENNReal.rpow_one]
  rw [lintegral_const_mul'' _ hF, ENNReal.mul_rpow_of_nonneg _ _ hi,
    ← ENNReal.rpow_mul, hpi, ENNReal.rpow_one]
  exact add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow (havg f hf A hfA) hi) _)
    (ENNReal.rpow_le_rpow (havg g hg B hgB) hi)

end AnomalousScaling.Weighted
