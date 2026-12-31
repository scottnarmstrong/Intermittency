module

public import QuenchedIntermittency.Flat.Analytic.Step3.Perturbation
public import AnomalousScaling.Prelim.Defs.Error
public import IntermittentField.Inviscid.PreA.Parameters
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.Ellipticity
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Perturb.CubeSmooth
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Perturb.SmoothGauge
import IntermittentField.Inviscid.Measure.Total

/-! # Lower ellipticity at `(1/8, 2)` in Step 3 of Proposition 9.2

The base gauge is controlled by `R_ν` via ABK26 (2.63) and (2.54). The perturbed
gauge obeys the unconditional estimate (2.116) with exponent `1/3`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.Lambda (unitCubeLambda_pos unitCubeLambda_eq_of_aeeq)

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- At `(1/8, 2)`, the inverse lower ellipticity of the unperturbed coefficient multiplied by
the effective diffusivity is at most `2 R_ν²`. -/
theorem qiflatS3_base_gauge (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
        (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 (coeffField ν.1 0 ω))⁻¹ ≤
      2 * ivpre_R M ν ω ^ 2 := by
  let a := (coeffField ν.1 0 ω).toFun
  let σ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0
  have hσ : 0 < σ := (Annealed.sigmaBar _ _).2
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have ha : IsUniformlyElliptic (rotCube (1 : Mat d) 0 0) a := by
    rw [compare_rotCube_one]
    exact coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1
  let e := homogErrorS (1 / 16) 1 0 0 a σ
  have he : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  have H := (AnomalousScaling.Exports.ellipticity_le_homogErrorS hR ha hσ
    (show (0 : ℝ) < 1 / 16 by norm_num)).2.2
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have hp : 0 < lambdaSq (originCube d 0) (1 / 16) (.finite 2) F :=
    lambdaSq_pos _ _ (by norm_num) (by norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible])
  have hm := lambdaSq_mono (originCube d 0) F (q := .finite 2)
    (show (0 : ℝ) < 1 / 16 by norm_num) (show (1 / 16 : ℝ) < 1 / 8 by norm_num)
    (by norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible])
  have hmono : (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 a)⁻¹ ≤
      (lowerEllipticity (1 / 16) (.finite 2) 1 0 0 a)⁻¹ := by
    rw [lowerEllipticity_eq hF, lowerEllipticity_eq hF]
    exact inv_anti₀ hp hm
  have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  change σ * (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 a)⁻¹ ≤ 2 * (1 + 2 * e) ^ 2
  exact ((mul_le_mul_of_nonneg_left hmono hσ.le).trans H).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right hsqrt he, he, sq_nonneg e])

/-- ABK26 (2.116) on the unit cube at `s=t=1/8`. The bound applies to each uniformly
elliptic base coefficient and an arbitrary perturbation from `SkewC2 d`. -/
theorem qiflatS3_perturbed_gauge (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : SkewC2 d) (H : UnitCubeSkewW2Infinity d),
      H.toLInfSkewMatrixFieldOn.1.1 = extendCube h.1.1 →
      ∀ (a : CoeffField d), IsUniformlyElliptic (cube (0 : Vec d) 0) a →
        let b : CoeffField d := fun x ↦ a x + (extendCube h.1.1 x : Mat d)
        let L := (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 a)⁻¹
        IsUniformlyElliptic (cube (0 : Vec d) 0) b ∧ 0 < L ∧
          (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 b)⁻¹ ≤
            6 * (1 + C * H.gradientW1Infinity * L) ^ (1 / 3 : ℝ) * L := by
  obtain ⟨C, hC, HC⟩ := lambda_sensitivity_unconditional hd
  refine ⟨C, hC, ?_⟩
  intro h H hH a ha b L
  let D := cube (0 : Vec d) 0
  let K : CoeffField d := extendCube h.1.1
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hrot := compare_rotCube_one (0 : Vec d) 0
  have hreg : IsSkewW2Infty D K := by
    change IsSkewW2Infty (cube (0 : Vec d) 0) (extendCube h.1.1)
    rw [cube_zero_eq]
    exact qiflatS3_skew_regularity h
  have hM : ∀ x ∈ D, matrixNorm (K x - (0 : Mat d)) ≤ (d : ℝ) ^ 2 * ‖h.1.1‖ := by
    intro x hx
    have hc : x ∈ Metric.closedBall (0 : Vec d) (1 / 2) := Metric.ball_subset_closedBall (IntermittentField.ivmeasA_cube_zero ▸ hx)
    have hK : K x = (h.1.1 ⟨x, hc⟩ : Mat d) := by
      change extendCube h.1.1 x = _
      simp only [extendCube, hc, dite_eq_left]
    rw [sub_zero, hK]
    refine (matrixNorm_le_matNorm _).trans ((matNorm_le_sum_abs_entries _).trans ?_)
    calc
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖h.1.1‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
          (ContinuousMap.norm_coe_le_norm _ _))
      _ = _ := by simp [pow_two, mul_assoc]
  have hb : IsUniformlyElliptic D b := by
    simpa only [sub_zero] using perturb_elliptic_add (cube_isDomain 0 0).1.measurableSet
      ha hreg (H := 0) (by simp [matTranspose]) hM
  have ha' : IsUniformlyElliptic (rotCube 1 0 0) a := hrot.symm ▸ ha
  have hb' : IsUniformlyElliptic (rotCube 1 0 0) b := hrot.symm ▸ hb
  obtain ⟨ca, hca, -, hLa, -⟩ := exists_unitCube_coeffOn_rotCube hR ha'
  obtain ⟨cb, hcb, -, hLb, -⟩ := exists_unitCube_coeffOn_rotCube hR hb'
  have hh : H.toLInfSkewMatrixFieldOn.1.1 =
      (fun z ↦ rigidPull 1 0 K ((3 : ℝ) ^ (0 : ℤ) • z)) := by
    rw [hH]
    funext z
    have hz : matVecMul (1 : Mat d) z = z := Matrix.one_mulVec z
    simp [rigidPull, matTranspose, hz]
    rfl
  have heq : CoeffOn.AEEq cb (perturbCoeffOn _ ca H.toLInfSkewMatrixFieldOn 1) :=
    hcb.trans (perturb_unit_add_aeeq hca hh).symm
  have hq : (Book.Ch02.MultiscaleExponent.finite 2).IsAdmissible := by norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible]
  have hLa' : 0 < L := by
    change 0 < (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 a)⁻¹
    rw [hLa]
    exact inv_pos.2 (unitCubeLambda_pos ca (by norm_num) hq)
  refine ⟨hb, hLa', ?_⟩
  have key := HC ca H (1 / 8) (1 / 8) (.finite 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq
  rw [← unitCubeLambda_eq_of_aeeq _ _ heq, ← hLb, ← hLa,
    show (2 * (1 / 8 : ℝ) / (1 - 2 * (1 / 8 : ℝ))) = 1 / 3 by norm_num] at key
  exact key

end QuenchedIntermittency.Flat
