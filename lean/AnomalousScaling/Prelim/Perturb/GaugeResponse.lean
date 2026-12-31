module

public import AnomalousScaling.Prelim.Perturb.SmoothTransport
public import Homogenization.Ambient.ScalarMatrix
public import AnomalousScaling.Prelim.Perturb.SmoothGauge
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Prelim.Perturb.NegGauge
import Algsuperdiff.Section24.Sensitivity.Provider.Response.Closure
import Algsuperdiff.Section24.Sensitivity.Provider.ResponseUnconditional.Provider
import Algsuperdiff.Frozen.Section24.UnitCubeMultiscale.HomogenizationError.UnitCubeHomogenizationErrorCharacterization
import Algsuperdiff.Section4.Provider.Annular.TransposeError
import Algsuperdiff.Section4.Support.ErrorSwitch
import Homogenization.Internal.Ch02.Adapters

/-!
# Response estimates on the unit cube

The two directional branches of the AZ coarse response are controlled by
ABK26's unconditional and small-perturbation response estimates.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.Path (perturbCoeffOn_toCoeffField_apply)
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Discharge (unitCubeLambda_transpose)
open Algsuperdiff.Section24.Sensitivity.Provider.ResponseUnconditional
  (vecNormSq_normalized_left vecDot_normalized)
open Algsuperdiff.Section3.Provider.CoarseEllipticity (adjointFamily adjointFamily_coeffOn)
open Algsuperdiff.Section4.Provider.Annular (homogenizationErrorOnCube_adjointFamily)
open Algsuperdiff.Section24.UnitCubeMultiscale (exists_compatibleTriadicCoeffFamily)
open Homogenization.Internal.Ch02 (book_responseJ_eq_ResponseJ)
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_unit_signed_response (a : CoeffOn (cubeDomain (originCube d 0)))
    {h g : UnitCubeSkewW2Infinity d}
    (hg : g.toLInfSkewMatrixFieldOn.1.1 = -h.toLInfSkewMatrixFieldOn.1.1) (p q : Vec d) :
    responseJ _ (perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1).transpose p q =
      responseJ _ (perturbCoeffOn _ a.transpose g.toLInfSkewMatrixFieldOn 1) p q := by
  apply responseJ_eq_ofAEEq
  filter_upwards [h.toLInfSkewMatrixFieldOn.2] with x hx
  change ((perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1).toCoeffField x).transpose =
    (perturbCoeffOn _ a.transpose g.toLInfSkewMatrixFieldOn 1).toCoeffField x
  have hh : (h.toLInfSkewMatrixFieldOn.1.1 x).transpose = -h.toLInfSkewMatrixFieldOn.1.1 x := by
    ext i j
    have hij := congrFun (congrFun hx i) j
    simp [symmPart] at hij
    change h.toLInfSkewMatrixFieldOn.1.1 x j i = -h.toLInfSkewMatrixFieldOn.1.1 x i j
    linarith
  rw [perturbCoeffOn_toCoeffField_apply, perturbCoeffOn_toCoeffField_apply, one_smul,
    one_smul, Matrix.transpose_add, hg, Pi.neg_apply, hh]
  rfl

theorem perturb_unit_coarseJ_le (a : CoeffOn (cubeDomain (originCube d 0))) {σ A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ e : Vec d, vecNorm e = 1 →
      responseJ _ a ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) ≤ A)
    (ht : ∀ e : Vec d, vecNorm e = 1 →
      responseJ _ a.transpose ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) ≤ A) :
    coarseJ (cubeDomain (originCube d 0)) a.toCoeffField σ ≤ A := by
  refine Real.sSup_le ?_ hA
  rintro _ ⟨e, he, rfl⟩
  exact max_le ((book_responseJ_eq_ResponseJ _ _ _ _).symm.trans_le (ha e he))
    ((book_responseJ_eq_ResponseJ _ a.transpose _ _).symm.trans_le (ht e he))

/-- The small smooth perturbation bound with the reference loading fixed. -/
theorem perturb_unit_response_small (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffOn (cubeDomain (originCube d 0)))
      (h : UnitCubeSkewW2Infinity d) (σ δ : ℝ), 0 < σ → 0 < δ → δ ≤ 1 →
      let L := (unitCubeLambda (3 / 8) (.finite 2) a)⁻¹
      h.gradientW1Infinity ≤ C⁻¹ * unitCubeLambda (3 / 8) (.finite 2) a →
      coarseJ (cubeDomain (originCube d 0))
        (perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1).toCoeffField σ ≤
        (1 + δ + C * h.gradientW1Infinity * L) *
          coarseJ (cubeDomain (originCube d 0)) a.toCoeffField σ +
        C * δ⁻¹ * (σ⁻¹ * h.w1Infinity ^ 2 * L + h.gradientW1Infinity ^ 2 * L ^ 2) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hmain⟩ :=
    Algsuperdiff.Section24.Sensitivity.Provider.Response.responseJ_sensitivity hd
  refine ⟨C, hC, ?_⟩
  intro a h σ δ hσ hδ hδ₁ L hgate
  let b := perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1
  obtain ⟨g, hg, hg₁, hg₂, _⟩ := exists_perturb_unit_neg h
  have hL : 0 ≤ L := (inv_nonneg.2 (Algsuperdiff.Section24.Sensitivity.Provider.Lambda.unitCubeLambda_pos
    a (by norm_num) (by norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible])).le)
  have hh : 0 ≤ h.gradientW1Infinity :=
    Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.gradientW1Infinity_nonneg h
  have hcoef : 0 ≤ 1 + δ + C * h.gradientW1Infinity * L := by positivity
  have hload (e : Vec d) (he : vecNorm e = 1) :
      vecNormSq ((Real.sqrt σ)⁻¹ • e) = σ⁻¹ ∧
        |vecDot ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e)| = 1 := by
    constructor
    · simpa only [one_mul] using vecNormSq_normalized_left one_pos hσ he
    · simpa only [one_mul, abs_one] using congrArg abs (vecDot_normalized one_pos hσ he)
  apply perturb_unit_coarseJ_le b
  · have := coarseJ_nonneg (cubeDomain (originCube d 0)) a.toCoeffField σ
    positivity
  · intro e he
    have H := hmain a h hgate ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) δ hδ hδ₁
    rw [(hload e he).1, (hload e he).2, one_mul] at H
    exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (perturb_coarse_branch_le_coarseJ a σ e he)) hcoef) _)
  · intro e he
    rw [perturb_unit_signed_response a hg]
    have hgate' : g.gradientW1Infinity ≤ C⁻¹ * unitCubeLambda (3 / 8) (.finite 2) a.transpose := by
      rwa [hg₁, unitCubeLambda_transpose]
    have H := hmain a.transpose g hgate' ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) δ hδ hδ₁
    rw [(hload e he).1, (hload e he).2, one_mul, hg₁, hg₂, unitCubeLambda_transpose] at H
    exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans (perturb_coarse_branch_le_coarseJ a σ e he)) hcoef) _)

theorem perturb_unit_error_transpose [NeZero d]
    (a : CoeffOn (cubeDomain (originCube d 0))) {σ : ℝ} (hσ : 0 < σ)
    (s : ℝ) (p q : Homogenization.Book.Ch02.MultiscaleExponent) :
    unitCubeHomogenizationError s p q a.transpose (scalarMatrix σ) =
      unitCubeHomogenizationError s p q a (scalarMatrix σ) := by
  obtain ⟨F, hF⟩ := exists_compatibleTriadicCoeffFamily a
  have hFt : CoeffOn.AEEq ((adjointFamily F).coeffOn (originCube d 0)) a.transpose := by
    rw [adjointFamily_coeffOn]
    exact hF.transpose
  rw [unitCubeHomogenizationError_characterization s p q a.transpose _ _ hFt,
    unitCubeHomogenizationError_characterization s p q a _ _ hF,
    homogenizationErrorOnCube_adjointFamily _ _ _ _ _ hσ]

theorem perturb_unit_response_large_branch [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffOn (cubeDomain (originCube d 0)))
      (h : UnitCubeSkewW2Infinity d) (σ : ℝ) (e : Vec d), 0 < σ → vecNorm e = 1 →
      let L := σ * (unitCubeLambda (1 / 8) (.finite 2) a)⁻¹
      let D := σ⁻¹ * h.gradientW1Infinity
      let V := σ⁻¹ * h.valueL2
      let E := unitCubeHomogenizationError (1 / 8) .infinity (.finite 2) a (scalarMatrix σ)
      responseJ _ (perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1)
        ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) ≤
          C * ((1 + D * L) ^ (1 / 3 : ℝ) * (E ^ 2 + L * V ^ 2) + D ^ 2 + (D * L) ^ 2) := by
  obtain ⟨C, hC, hmain⟩ :=
    Algsuperdiff.Section24.Sensitivity.Provider.ResponseUnconditional.responseJ_sensitivity_unconditional hd
  refine ⟨C, hC, ?_⟩
  intro a h σ e hσ he L D V E
  have H := hmain a h (1/8) (1/8) 1 σ e (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos hσ he
  norm_num at H
  rw [← inv_pow] at H
  have hL : 0 ≤ L := mul_nonneg hσ.le
    (inv_nonneg.2 (Algsuperdiff.Section24.Sensitivity.Provider.Lambda.unitCubeLambda_pos a
      (by norm_num) (by norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible])).le)
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.2 hσ.le)
    (Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.gradientW1Infinity_nonneg h)
  have heq : h.gradientW1Infinity * (unitCubeLambda (1 / 8) (.finite 2) a)⁻¹ = D * L := by
    dsimp [D, L]
    field_simp
  rw [heq] at H
  obtain ⟨F, hF⟩ := exists_compatibleTriadicCoeffFamily a
  have hE : (unitCubeHomogenizationError (1 / 8) (.finite 2) (.finite 2) a (scalarMatrix σ)) ^ 2 ≤
      E ^ 2 := by
    dsimp [E]
    rw [unitCubeHomogenizationError_characterization _ _ _ a _ F hF,
      unitCubeHomogenizationError_characterization _ _ _ a _ F hF]
    exact Algsuperdiff.Section4.Support.homogenizationErrorOnCube_two_two_sq_le_infinity_two_sq
      _ (by norm_num) F _
  have hmin : (min 1 (D * L)) ^ 2 ≤ (D * L) ^ 2 :=
    pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg hD hL)) (min_le_right ..) _
  have hP : 0 ≤ (1 + D * L) ^ (1 / 3 : ℝ) := by positivity
  refine H.trans ?_
  have hbound := add_le_add_right (mul_le_mul_of_nonneg_left hmin hC.le)
    (C * (1 + D * L) ^ (1 / 3 : ℝ) * E ^ 2 +
      C * L * (1 + D * L) ^ (1 / 3 : ℝ) * (σ⁻¹ ^ 2 * h.valueL2 ^ 2) +
      C * σ⁻¹ ^ 2 * h.gradientW1Infinity ^ 2)
  have hfirst := mul_le_mul_of_nonneg_left hE (mul_nonneg hC.le hP)
  change _ ≤ C * (_ + D ^ 2 + _)
  calc
    _ ≤ C * (1 + D * L) ^ (1 / 3 : ℝ) * E ^ 2 +
        C * L * (1 + D * L) ^ (1 / 3 : ℝ) * (σ⁻¹ ^ 2 * h.valueL2 ^ 2) +
        C * σ⁻¹ ^ 2 * h.gradientW1Infinity ^ 2 + C * min 1 (D * L) ^ 2 := by
      rw [mul_assoc C σ ((unitCubeLambda (1 / 8) (.finite 2) a)⁻¹)]
      exact add_le_add_left (add_le_add_left (add_le_add_left hfirst _) _) _
    _ ≤ _ := hbound.trans_eq (by dsimp only [D, V]; ring)

/-- ABK26's unconditional estimate at (s=t=1/8) for the AZ response. -/
theorem perturb_unit_response_large [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffOn (cubeDomain (originCube d 0)))
      (h : UnitCubeSkewW2Infinity d) (σ : ℝ), 0 < σ →
      let L := σ * (unitCubeLambda (1 / 8) (.finite 2) a)⁻¹
      let D := σ⁻¹ * h.gradientW1Infinity
      let V := σ⁻¹ * h.valueL2
      let E := unitCubeHomogenizationError (1 / 8) .infinity (.finite 2) a (scalarMatrix σ)
      coarseJ (cubeDomain (originCube d 0))
        (perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1).toCoeffField σ ≤
        C * ((1 + D * L) ^ (1 / 3 : ℝ) * (E ^ 2 + L * V ^ 2) + D ^ 2 + (D * L) ^ 2) := by
  obtain ⟨C, hC, hbranch⟩ := perturb_unit_response_large_branch hd
  refine ⟨C, hC, ?_⟩
  intro a h σ hσ L D V E
  let b := perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1
  obtain ⟨g, hg, hg₁, _, hg₂⟩ := exists_perturb_unit_neg h
  have hL : 0 ≤ L := mul_nonneg hσ.le
    (inv_nonneg.2 (Algsuperdiff.Section24.Sensitivity.Provider.Lambda.unitCubeLambda_pos a
      (by norm_num) (by norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible])).le)
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.2 hσ.le)
    (Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.gradientW1Infinity_nonneg h)
  apply perturb_unit_coarseJ_le b (by positivity)
  · exact fun e he ↦ hbranch a h σ e hσ he
  · intro e he
    show responseJ _ b.transpose _ _ ≤ _
    rw [perturb_unit_signed_response a hg]
    have H := hbranch a.transpose g σ e hσ he
    dsimp only at H
    simpa only [hg₁, hg₂, perturb_unit_error_transpose a hσ, unitCubeLambda_transpose] using H

end AnomalousScaling
