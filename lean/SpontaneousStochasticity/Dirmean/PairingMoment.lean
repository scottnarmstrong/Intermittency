module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The mixed Hölder estimate for a local pairing error -/

public section

namespace SpontaneousStochasticity.Dirmean

open MeasureTheory
open scoped ENNReal

private theorem dirichlet_lintegral_product_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {r p q : ℝ} (hr : 0 < r) (hp : 0 < p) (hq : 0 < q)
    (hpq : (p / r).HolderConjugate (q / r)) :
    (∫⁻ ω, (f ω * g ω) ^ r ∂μ) ^ (1 / r) ≤
      (∫⁻ ω, (f ω) ^ p ∂μ) ^ (1 / p) * (∫⁻ ω, (g ω) ^ q ∂μ) ^ (1 / q) := by
  have hp' : r * (p / r) = p := by field_simp
  have hq' : r * (q / r) = q := by field_simp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hf.pow_const r) (hg.pow_const r)
  simp only [Pi.mul_apply, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    ← ENNReal.rpow_mul, hp', hq'] at h
  have hmul := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / r)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / (p / r) * (1 / r) = 1 / p by field_simp,
    show 1 / (q / r) * (1 / r) = 1 / q by field_simp] at hmul

/-- The expected local error uses the fourth pairing moment, the
sixteenth regularity moment, the order-16/3 Hölder moment, and L² energy. -/
theorem dirichlet_pairing_error_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {S R N D : Ω → ℝ≥0∞}
    (hS : AEMeasurable S μ) (hR : AEMeasurable R μ)
    (hN : AEMeasurable N μ) (hD : AEMeasurable D μ)
    {C : ℝ≥0∞} (he : ∀ᵐ ω ∂μ, ENNReal.ofReal |f ω| ≤ C * (S ω * R ω * N ω * D ω))
    (hfin : C * ((∫⁻ ω, (S ω) ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) *
      (∫⁻ ω, (R ω) ^ (16 : ℝ) ∂μ) ^ (1 / 16 : ℝ) *
      (∫⁻ ω, (N ω) ^ (16 / 3 : ℝ) ∂μ) ^ (3 / 16 : ℝ) *
      (∫⁻ ω, (D ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) < ⊤) :
    Integrable f μ ∧ ENNReal.ofReal |(∫ ω, f ω ∂μ)| ≤
      C * ((∫⁻ ω, (S ω) ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) *
        (∫⁻ ω, (R ω) ^ (16 : ℝ) ∂μ) ^ (1 / 16 : ℝ) *
        (∫⁻ ω, (N ω) ^ (16 / 3 : ℝ) ∂μ) ^ (3 / 16 : ℝ) *
        (∫⁻ ω, (D ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by
  have hp := dirichlet_lintegral_product_rpow hS hR
    (r := 16 / 5) (p := 4) (q := 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Real.holderConjugate_iff])
  have hq := dirichlet_lintegral_product_rpow (hS.mul hR) hN
    (r := 2) (p := 16 / 5) (q := 16 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Real.holderConjugate_iff])
  have hr := dirichlet_lintegral_product_rpow ((hS.mul hR).mul hN) hD
    (r := 1) (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Real.holderConjugate_iff])
  rw [show 1 / (16 / 3 : ℝ) = 3 / 16 by norm_num] at hq
  simp only [Pi.mul_apply, div_one, ENNReal.rpow_one] at hp hq hr
  have hbound := hr.trans (mul_le_mul_left (hq.trans (mul_le_mul_left hp _)) _)
  have hi := lintegral_mono_ae he
  have hm : AEMeasurable (fun ω => S ω * R ω * N ω * D ω) μ := ((hS.mul hR).mul hN).mul hD
  rw [lintegral_const_mul'' C hm] at hi
  have ht := hi.trans (mul_le_mul_right hbound C)
  have hff : Integrable f μ := by
    refine ⟨hf, ?_⟩
    simp only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs]
    exact ht.trans_lt hfin
  refine ⟨hff, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (∫ ω, ‖f ω‖ ∂μ) :=
      ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm f)
    _ = (∫⁻ ω, ENNReal.ofReal |f ω| ∂μ) := by
      rw [ofReal_integral_norm_eq_lintegral_enorm hff]
      simp only [Real.enorm_eq_ofReal_abs]
    _ ≤ _ := ht

end SpontaneousStochasticity.Dirmean
