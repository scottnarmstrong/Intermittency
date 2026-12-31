module

public import AZCondensed.Prelim.Fractional.Norms
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Homogenization.Ambient.CoefficientFieldHilbert

/-! # Triangle and volume bounds for the mixed forcing norm -/

public section

open MeasureTheory Homogenization Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ} {V W : Set (Vec d)}

private theorem euclidean_norm_add_le (u v : Vec d) :
    euclideanNorm (u + v) ≤ euclideanNorm u + euclideanNorm v := by
  simp only [euclideanNorm_eq_norm_ofVec, ← HilbertVec.ofVecL_apply, map_add]
  exact norm_add_le _ _

private theorem fracSeminorm_forcing_add_le (hV : volume V ≠ ⊤)
    (F G : Vec d → Vec d) (hF : MemVectorL2 V F) (hG : MemVectorL2 V G) :
    Prelim.fracSeminorm (1 / 4) V (F + G) ≤
      Prelim.fracSeminorm (1 / 4) V F + Prelim.fracSeminorm (1 / 4) V G := by
  let μ : Measure (Vec d) := volume.restrict V
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hV
  let c := -((d : ℝ) + 2 * (1 / 4))
  let D (p : Vec d × Vec d) := ENNReal.ofReal (euclideanDist p.1 p.2) ^ (c / 2)
  let A (f : Vec d → Vec d) (p : Vec d × Vec d) :=
    ENNReal.ofReal (euclideanNorm (f p.1 - f p.2)) * D p
  have hnorm : Continuous (euclideanNorm : Vec d → ℝ) := by
    have he : (fun x : Vec d ↦ ‖HilbertVec.ofVecL d x‖) = euclideanNorm :=
      funext fun x ↦ (euclideanNorm_eq_norm_ofVec x).symm
    rw [← he]
    exact (HilbertVec.ofVecL d).continuous.norm
  have hD : Measurable D :=
    (hnorm.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.pow_const _
  have hA (f : Vec d → Vec d) (hf : MemVectorL2 V f) : AEMeasurable (A f) (μ.prod μ) := by
    have hm : AEMeasurable f μ := hf.aemeasurable
    exact ((hnorm.measurable.comp_aemeasurable
      (hm.comp_fst.sub hm.comp_snd)).ennreal_ofReal).mul hD.aemeasurable
  have hrepr (f : Vec d → Vec d) (hf : MemVectorL2 V f) :
      Prelim.fracSeminorm (1 / 4) V f =
        ((volume V)⁻¹) ^ (1 / 2 : ℝ) * (∫⁻ p, A f p ^ (2 : ℝ) ∂μ.prod μ) ^ (1 / 2 : ℝ) := by
    rw [lintegral_prod _ ((hA f hf).pow_const _), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    unfold Prelim.fracSeminorm
    congr 2
    apply lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    dsimp [A, D]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (euclideanNorm_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two, euclideanNorm_sq]
  have hpt (p : Vec d × Vec d) : A (F + G) p ≤ (A F + A G) p := by
    change ENNReal.ofReal (euclideanNorm ((F p.1 + G p.1) - (F p.2 + G p.2))) * D p ≤
      ENNReal.ofReal (euclideanNorm (F p.1 - F p.2)) * D p +
      ENNReal.ofReal (euclideanNorm (G p.1 - G p.2)) * D p
    rw [show (F p.1 + G p.1) - (F p.2 + G p.2) = (F p.1 - F p.2) + (G p.1 - G p.2) by abel,
      ← add_mul, ← ENNReal.ofReal_add (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (euclidean_norm_add_le _ _)) le_rfl
  rw [hrepr _ (hF.add hG), hrepr F hF, hrepr G hG, ← mul_add]
  apply mul_le_mul' le_rfl
  exact (ENNReal.rpow_le_rpow
    (lintegral_mono fun p ↦ ENNReal.rpow_le_rpow (hpt p) (by norm_num)) (by norm_num)).trans
    (ENNReal.lintegral_Lp_add_le (hA F hF) (hA G hG) (by norm_num))

private theorem fracSeminorm_forcing_mono (hsub : V ⊆ W) (hV : 0 < (volume V).toReal)
    (hW : 0 < (volume W).toReal) (F : Vec d → Vec d) :
    Prelim.fracSeminorm (1 / 4) V F ≤
      ENNReal.ofReal (Real.sqrt ((volume W).toReal / (volume V).toReal)) *
        Prelim.fracSeminorm (1 / 4) W F := by
  obtain ⟨hVz, hVt⟩ := ENNReal.toReal_pos_iff.1 hV
  obtain ⟨hWz, hWt⟩ := ENNReal.toReal_pos_iff.1 hW
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_div_of_pos hV, ENNReal.ofReal_toReal hWt.ne, ENNReal.ofReal_toReal hVt.ne]
  unfold Prelim.fracSeminorm
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), div_eq_mul_inv (volume W) (volume V)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [mul_comm (volume W), mul_assoc,
    ← mul_assoc (volume W) (volume W)⁻¹, ENNReal.mul_inv_cancel hWz.ne' hWt.ne, one_mul]
  apply mul_le_mul' le_rfl
  have hr : volume.restrict V ≤ volume.restrict W := Measure.restrict_mono_set _ hsub
  exact (lintegral_mono fun _ ↦ lintegral_mono' hr le_rfl).trans (lintegral_mono' hr le_rfl)

/-- Restricting one summand to a subcube in the forcing difference costs the
square root of the volume ratio. For a common domain the constant is one. -/
theorem fracFullNorm_add_restrict_le (L : ℤ)
    (hsub : V ⊆ W) (hV : 0 < (volume V).toReal) (hW : 0 < (volume W).toReal)
    (F G : Vec d → Vec d) (hF : MemVectorL2 V F) (hG : MemVectorL2 W G) :
    Prelim.fracFullNorm L V (F + G) ≤ Prelim.fracFullNorm L V F +
      ENNReal.ofReal (Real.sqrt ((volume W).toReal / (volume V).toReal)) *
        Prelim.fracFullNorm L W G := by
  have hgV := hG.mono_measure (Measure.restrict_mono_set _ hsub)
  have hn {U : Set (Vec d)} {f : Vec d → Vec d} (hf : MemVectorL2 U f) :
      MemLp (fun x ↦ euclideanNorm (f x)) 2 (volume.restrict U) := by
    simpa only [euclideanNorm_eq_norm_ofVec, ← HilbertVec.ofVecL_apply, Function.comp_apply] using
      ((HilbertVec.ofVecL d).comp_memLp' hf).norm
  have h₂ : normalizedL2On V (fun y ↦ euclideanNorm ((F + G) y)) ≤
      normalizedL2On V (fun y ↦ euclideanNorm (F y)) +
        normalizedL2On V (fun y ↦ euclideanNorm (G y)) := by
    refine le_trans ?_ (normalizedL2On_add_le (hn hF) (hn hgV))
    apply normalizedL2On_le_of_sq_le (normalizedL2On_nonneg _ _)
    rw [normalizedL2On_sq]
    unfold volumeAverage
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply integral_mono_ae (hn (hF.add hgV)).integrable_sq ((hn hF).add (hn hgV)).integrable_sq
    exact ae_of_all _ fun y ↦ pow_le_pow_left₀ (euclideanNorm_nonneg _)
      (euclidean_norm_add_le (F y) (G y)) _
  have hG₂ := normalizedL2On_le_of_subset hsub hW hV (hn hG).integrable_sq
  let R := ENNReal.ofReal (Real.sqrt ((volume W).toReal / (volume V).toReal))
  have h₂' : ENNReal.ofReal (normalizedL2On V (fun y ↦ euclideanNorm ((F + G) y))) ≤
      ENNReal.ofReal (normalizedL2On V (fun y ↦ euclideanNorm (F y))) +
        R * ENNReal.ofReal (normalizedL2On W (fun y ↦ euclideanNorm (G y))) := by
    have hr : 0 ≤ Real.sqrt ((volume W).toReal / (volume V).toReal) := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add
      (normalizedL2On_nonneg _ _) (mul_nonneg hr (normalizedL2On_nonneg _ _))]
    exact ENNReal.ofReal_le_ofReal (h₂.trans (add_le_add le_rfl hG₂))
  have hs := (fracSeminorm_forcing_add_le (ENNReal.toReal_pos_iff.1 hV).2.ne F G hF hgV).trans
    (add_le_add le_rfl (fracSeminorm_forcing_mono hsub hV hW G))
  unfold Prelim.fracFullNorm
  calc
    _ ≤ _ := add_le_add h₂' (mul_le_mul' le_rfl hs)
    _ = _ := by
      simp only [R, mul_add]
      ring

end AZCondensed.Local
