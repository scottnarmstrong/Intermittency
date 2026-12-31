module

public import AnomalousScaling.Proof.Recurrence.Perturbation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrating the three Taylor errors -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Proof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem recurrence_integral_of_nonneg_bound {F : Ω → ℝ} (hF : AEMeasurable F μ) (hF₀ : ∀ ω, 0 ≤ F ω)
    {C : ℝ} (hC : 0 ≤ C) {S : ℝ≥0∞} (hS : S < ⊤)
    (h : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) ≤ ENNReal.ofReal C * S) :
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ C * S.toReal := by
  have hn := ae_of_all μ hF₀
  have hint : Integrable F μ :=
    ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2
      (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS))⟩
  have hnonneg : 0 ≤ C * S.toReal := mul_nonneg hC ENNReal.toReal_nonneg
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hnonneg).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint hn, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hS.ne]
  exact h

/-- The order-two mixed bound and the order-(p) final-remainder bound control the
integrated expansion error and prove finiteness of the parent moment. -/
theorem recurrence_integrated_error {p γ C D : ℝ} (hp : 2 ≤ p) (hγ : 0 ≤ γ)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hsmall : p ^ 2 * γ ≤ 1) {S : ℝ≥0∞} (hS : S < ⊤)
    {R T W F G Q : Ω → ℝ}
    (hR : AEMeasurable R μ) (hT : AEMeasurable T μ) (hW : AEMeasurable W μ)
    (hR0 : ∀ ω, 0 ≤ R ω) (hW0 : ∀ ω, 0 ≤ W ω)
    (hF : AEMeasurable F μ)
    (hG : Integrable G μ) (hQ : Integrable Q μ)
    (hRp : (∫⁻ ω, ENNReal.ofReal (R ω ^ p) ∂μ) ≤ ENNReal.ofReal C * S)
    (hRT : (∫⁻ ω, ENNReal.ofReal (R ω ^ (p - 2) * T ω ^ 2) ∂μ) ≤ ENNReal.ofReal (C * γ) * S)
    (hWp : (∫⁻ ω, ENNReal.ofReal (W ω ^ p) ∂μ) ≤ ENNReal.ofReal ((D * p * γ) ^ p) * S)
    (herr : ∀ ω, |F ω - G ω - p * Q ω| ≤
      2 * p ^ 2 * (R ω ^ (p - 2) * T ω ^ 2) + p * (W ω * (R ω + W ω) ^ (p - 1))) :
    Integrable F μ ∧
    |(∫ ω, F ω ∂μ) - (∫ ω, G ω ∂μ) - p * (∫ ω, Q ω ∂μ)| ≤
      (2 * C + C * D * Real.exp D) * p ^ 2 * γ * S.toReal := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  let V (ω : Ω) := R ω ^ (p - 2) * T ω ^ 2
  let Z (ω : Ω) := W ω * (R ω + W ω) ^ (p - 1)
  have hV : AEMeasurable V μ := (hR.pow_const _).mul (hT.pow_const _)
  have hZ : AEMeasurable Z μ := hW.mul ((hR.add hW).pow_const _)
  have hV0 (ω) : 0 ≤ V ω := mul_nonneg (Real.rpow_nonneg (hR0 ω) _) (sq_nonneg _)
  have hZ0 (ω) : 0 ≤ Z ω := mul_nonneg (hW0 ω) (Real.rpow_nonneg (add_nonneg (hR0 ω) (hW0 ω)) _)
  have hVint := recurrence_integral_of_nonneg_bound hV hV0 (mul_nonneg hC0 hγ) hS hRT
  have hZint : Integrable Z μ ∧ (∫ ω, Z ω ∂μ) ≤ C * D * Real.exp D * (p * γ) * S.toReal := by
    refine recurrence_integral_of_nonneg_bound hZ hZ0 (by positivity) hS ?_
    have h := recurrence_lintegral_perturbation hp hγ hC hD hsmall hR.ennreal_ofReal hW.ennreal_ofReal
      (S := S)
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hR0 _) hp0] at h
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hW0 _) hp0] at h
    have hh := h hRp hWp
    convert hh using 2
    funext ω
    dsimp [Z]
    rw [ENNReal.ofReal_mul (hW0 _), ← ENNReal.ofReal_add (hR0 _) (hW0 _),
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg (hR0 _) (hW0 _)) hp1]
  let E (ω : Ω) := F ω - G ω - p * Q ω
  have hEintegrable : Integrable E μ :=
    ((hVint.1.const_mul (2 * p ^ 2)).add (hZint.1.const_mul p)).mono'
      ((hF.aestronglyMeasurable.sub hG.1).sub (hQ.1.const_mul p))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact herr ω)
  have hFint : Integrable F μ := by
    have hf : Integrable (fun ω ↦ E ω + p * Q ω + G ω) μ :=
      (hEintegrable.add (hQ.const_mul p)).add hG
    simpa only [E, sub_add_cancel] using hf
  refine ⟨hFint, ?_⟩
  have hFG : Integrable (fun ω ↦ F ω - G ω) μ := hFint.sub hG
  rw [← integral_const_mul, ← integral_sub hFint hG, ← integral_sub hFG (hQ.const_mul p)]
  refine abs_integral_le_integral_abs.trans ((integral_mono hEintegrable.abs
    ((hVint.1.const_mul (2 * p ^ 2)).add (hZint.1.const_mul p)) herr).trans ?_)
  change (∫ ω, 2 * p ^ 2 * V ω + p * Z ω ∂μ) ≤ _
  rw [integral_add (hVint.1.const_mul _) (hZint.1.const_mul _), integral_const_mul, integral_const_mul]
  calc
    _ ≤ 2 * p ^ 2 * (C * γ * S.toReal) + p * (C * D * Real.exp D * (p * γ) * S.toReal) :=
      add_le_add (mul_le_mul_of_nonneg_left hVint.2 (by positivity))
        (mul_le_mul_of_nonneg_left hZint.2 hp0)
    _ = _ := by ring

end AnomalousScaling.Proof
