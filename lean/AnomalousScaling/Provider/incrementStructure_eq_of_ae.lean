module

public import AnomalousScaling.Frozen.Defs.incrementStructure
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Group.Measure

/-! Proof of `AnomalousScaling.incrementStructure_eq_of_ae`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

private theorem increment_shift_mapsTo (R : Mat d) (e' : Vec d) (m : ℤ) (r : ℝ)
    (he' : Book.Ch02.vecNorm e' = 1) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)) :
    Set.MapsTo (fun x ↦ x + r • matVecMul R e') (rotCube R 0 (m - 2)) (rotCube R 0 m) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y + r • e', ?_, (Matrix.mulVec_add R y (r • e')).trans ?_⟩
  · have hy' : ‖y‖ < (3 : ℝ) ^ (m - 2) / 2 := by
      simpa only [sub_zero] using mem_cube_iff_norm_sub_lt.1 hy
    have he'₁ : ‖e'‖ ≤ 1 := he' ▸ Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm e'
    have hshift : ‖r • e'‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le he'₁
    have hpow (k : ℤ) : (3 : ℝ) ^ (m - k) = (3 : ℝ) ^ m / (3 : ℝ) ^ k :=
      zpow_sub₀ (by norm_num) _ _
    have h3 : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) _
    apply mem_cube_iff_norm_sub_lt.2
    rw [sub_zero]
    calc
      ‖y + r • e'‖ ≤ ‖y‖ + ‖r • e'‖ := norm_add_le _ _
      _ < (3 : ℝ) ^ (m - 2) / 2 + (3 : ℝ) ^ (m - 5) :=
        add_lt_add_of_lt_of_le hy' (hshift.trans hrm)
      _ ≤ (3 : ℝ) ^ m / 2 := by rw [hpow 2, hpow 5]; norm_num; linarith
  · exact congrArg (fun z ↦ matVecMul R y + z) (Matrix.mulVec_smul R r e')

/-- Independence of the representative: `𝒟_p(m, r)` is unchanged when `u_m^R` is replaced, for every
environment and rotation, by any function equal to it almost everywhere on `R□_m`, in particular by
its continuous representative. -/
theorem incrementStructure_eq_of_ae (M : ABKModel d) (e e' : Vec d) (p : ℝ) (m : ℤ) (r : ℝ)
    (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1) (hp : 2 ≤ p)
    (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5))
    (v : (ℤ → ShellField d) → Matrix.orthogonalGroup (Fin d) ℝ → Vec d → ℝ)
    (hv : haveI := neZero_of_model M
      ∀ ω R, v ω R =ᵐ[volume.restrict (rotCube R.1 0 m)]
        TwoLevel.solutionFun (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2.1) e 0) :
    incrementStructure M e e' p m r he he' hp hr hrm =
      ENNReal.ofReal (kappa d p * r ^ p)⁻¹ *
        ∫⁻ ω, (∫⁻ R,
          (⨍⁻ x in rotCube R.1 0 (m - 2),
            ENNReal.ofReal (|v ω R (x + r • matVecMul R.1 e') - v ω R x| ^ p) ∂volume)
          ∂haarO d) ∂M.P.toMeasure := by
  unfold incrementStructure
  congr 1
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro R
  apply laverage_congr
  have hsub : rotCube R.1 0 (m - 2) ⊆ rotCube R.1 0 m :=
    Set.image_mono (cube_sub_two_subset 0 m)
  have hbase := (hv ω R).filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
  have htranslate := (measurePreserving_add_right volume (r • matVecMul R.1 e')).quasiMeasurePreserving
  have hmaps := increment_shift_mapsTo R.1 e' m r he' hr hrm
  have hshift := (htranslate.restrict hmaps).ae_eq_comp (hv ω R)
  filter_upwards [hbase, hshift] with x hx hx'
  dsimp only [Function.comp_apply] at hx'
  rw [← hx, ← hx']

end

end AnomalousScaling.Provider
