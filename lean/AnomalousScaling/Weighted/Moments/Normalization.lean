module

public import AnomalousScaling.Frozen.Defs.normalization
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Defs.Rotation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform exponential bounds for the rotational normalization -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The factor on the right of (08:702) comes from an open neighborhood of the identity. -/
theorem exists_normalization_bounds (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {e' : Vec d}, vecNorm e' = 1 → ∀ {p : ℝ}, 1 ≤ p →
      1 ≤ C ^ p * normalization e' p ∧ normalization e' p ≤ 1 := by
  let G := Matrix.orthogonalGroup (Fin d) ℝ
  let f : G → ℝ := fun R ↦ |vecDot (matVecMul R.1 (firstCoordVec d)) (firstCoordVec d)|
  have hf : Continuous f :=
    continuous_abs.comp ((continuous_subtype_val.matrix_mulVec continuous_const).dotProduct
      continuous_const)
  have he : firstCoordVec d = Pi.single (0 : Fin d) 1 := by
    funext i
    simp only [firstCoordVec, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
  have hnorm : vecNorm (firstCoordVec d) = 1 := by
    rw [vecNorm, he, PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hdot : vecDot (firstCoordVec d) (firstCoordVec d) = 1 := by
    rw [vecDot, he, Finset.sum_eq_single (0 : Fin d)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hf1 : f 1 = 1 := by
    dsimp only [f]
    rw [OneMemClass.coe_one, show matVecMul (1 : Mat d) (firstCoordVec d) = firstCoordVec d
      from Matrix.one_mulVec _, hdot, abs_one]
  have hf_le (R : G) : f R ≤ 1 :=
    (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans_eq (by
      rw [vecNorm_matVecMul_orthogonal R.2, hnorm, mul_one])
  let U := {R : G | (1 / 2 : ℝ) < f R}
  have hU : IsOpen U := isOpen_lt continuous_const hf
  have := isProbabilityMeasure_haarO (d := d)
  have : (haarO d).IsHaarMeasure := by unfold haarO; infer_instance
  let m := (haarO d).real U
  have hm : 0 < m := ENNReal.toReal_pos (hU.measure_pos (haarO d)
    ⟨1, by change 1 / 2 < f 1; rw [hf1]; norm_num⟩).ne' (measure_ne_top _ _)
  have hm₁ : m ≤ 1 := by
    dsimp only [m]
    exact measureReal_le_one
  refine ⟨2 / m, (le_div_iff₀ hm).2 (by linarith only [hm₁]), ?_⟩
  intro e' he' p hp
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hg : Continuous fun R ↦ f R ^ p := hf.rpow_const (fun _ ↦ Or.inr hp₀)
  have hgi : Integrable (fun R ↦ f R ^ p) (haarO d) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [normalization, he', Real.one_rpow, mul_one, kappa]
  change 1 ≤ (2 / m) ^ p * (∫ R, f R ^ p ∂haarO d) ∧ (∫ R, f R ^ p ∂haarO d) ≤ 1
  have hlo : m * (1 / 2 : ℝ) ^ p ≤ ∫ R, f R ^ p ∂haarO d := by
    calc
      _ = ∫ R in U, (1 / 2 : ℝ) ^ p ∂haarO d := by rw [integral_const, smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ,
        Set.univ_inter]
      _ ≤ ∫ R in U, f R ^ p ∂haarO d :=
        setIntegral_mono_on (integrable_const _) hgi.integrableOn hU.measurableSet
          (fun R hR ↦ Real.rpow_le_rpow (by norm_num) (le_of_lt hR) hp₀)
      _ ≤ _ := setIntegral_le_integral hgi (Filter.Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)
  have hm_pow : m ^ p ≤ m := by
    exact (Real.rpow_le_rpow_of_exponent_ge hm hm₁ hp).trans_eq (Real.rpow_one m)
  constructor
  · calc
      1 = (2 / m) ^ p * (m ^ p * (1 / 2 : ℝ) ^ p) := by
        rw [← Real.mul_rpow hm.le (by norm_num), ← Real.mul_rpow (by positivity) (by positivity)]
        rw [show 2 / m * (m * (1 / 2 : ℝ)) = 1 by field_simp, Real.one_rpow]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hm_pow (by positivity)).trans hlo) (by positivity)
  · calc
      _ ≤ ∫ _ : G, (1 : ℝ) ∂haarO d := integral_mono hgi (integrable_const _)
        fun R ↦ (Real.rpow_le_rpow (abs_nonneg _) (hf_le R) hp₀).trans_eq (Real.one_rpow _)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]

end AnomalousScaling.Weighted
