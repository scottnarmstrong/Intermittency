module

public import AZCondensed.Frozen.Defs.homogenizationAtom
public import Algsuperdiff.Frozen.Section24.ResponseJSensitivityUnconditional
import AZCondensed.Prelim.Dirichlet.CoarseEllipticity
import Algsuperdiff.Section24.Sensitivity.Provider.ResponseUnconditional.Provider
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.UnitCube
import Algsuperdiff.Section24.Sensitivity.Provider.Lambda.Spine
import Algsuperdiff.Section24.Sensitivity.Provider.Lambda.CubeRatio
import Algsuperdiff.Section4.Provider.Annular.TransposeError
import Algsuperdiff.Section4.Support.ErrorSwitch
import Homogenization.Internal.Ch02.Adapters

/-! # The response atom under a skew perturbation on the unit cube

Adapted from `AnomalousScaling/Prelim/Perturb/GaugeResponse.lean` and
`AnomalousScaling/Prelim/Perturb/NegGauge.lean`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Homogenization.Internal.Ch02 (book_responseJ_eq_ResponseJ)
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.UnitCubeMultiscale (exists_compatibleTriadicCoeffFamily)
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz (gradientW1Infinity_nonneg)
open Algsuperdiff.Section24.Sensitivity.Provider.Lambda (unitCubeLambda_pos matrixNorm_smul)
open Algsuperdiff.Section24.Sensitivity.Provider.Path (perturbCoeffOn_toCoeffField_apply)
open Algsuperdiff.Section3.Provider.CoarseEllipticity (adjointFamily adjointFamily_coeffOn)
open Algsuperdiff.Section4.Provider.Annular (homogenizationErrorOnCube_adjointFamily)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Necas

variable {d : ℕ}

private theorem weakPartial_neg {U : Set (Vec d)} {i : Fin d}
    {f g : Vec d → ℝ} (h : HasWeakPartialDerivOn U i f g) :
    HasWeakPartialDerivOn U i (-f) (-g) := by
  intro φ hφ hc hs
  simp only [Pi.neg_apply, neg_mul, integral_neg, h φ hφ hc hs]

private theorem matrixNorm_neg (A : Mat d) : matrixNorm (-A) = matrixNorm A := by
  rw [← neg_one_smul ℝ A, matrixNorm_smul, abs_neg, abs_one, one_mul]

private theorem derivativeNorm_neg (D : Vec d →L[ℝ] Mat d) :
    matrixDerivativeNorm (-D) = matrixDerivativeNorm D := by
  unfold matrixDerivativeNorm
  simp only [neg_apply, matrixNorm_neg]

private theorem secondDerivativeNorm_neg (T : Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :
    matrixSecondDerivativeNorm (-T) = matrixSecondDerivativeNorm T := by
  change sSup (Set.range fun v : {v : Vec d // vecNorm v ≤ 1} ↦ matrixDerivativeNorm (-(T v.1))) =
    sSup (Set.range fun v : {v : Vec d // vecNorm v ≤ 1} ↦ matrixDerivativeNorm (T v.1))
  exact congrArg (fun f : {v : Vec d // vecNorm v ≤ 1} → ℝ ↦ sSup (Set.range f))
    (funext fun v ↦ derivativeNorm_neg (T v.1))

private noncomputable def negUnitSkew (h : UnitCubeSkewW2Infinity d) : UnitCubeSkewW2Infinity d :=
  { toLInfSkewMatrixFieldOn :=
      ⟨⟨-h.toLInfSkewMatrixFieldOn.1.1, fun i j ↦ (h.toLInfSkewMatrixFieldOn.1.2 i j).neg⟩,
        h.toLInfSkewMatrixFieldOn.2.mono fun x hx ↦ by
          change symmPart (-h.toLInfSkewMatrixFieldOn.1.1 x) = 0
          rw [show symmPart (-h.toLInfSkewMatrixFieldOn.1.1 x) =
              -symmPart (h.toLInfSkewMatrixFieldOn.1.1 x) by
            ext i j
            simp [symmPart]
            ring, hx, neg_zero]⟩
    firstDeriv := -h.firstDeriv
    secondDeriv := -h.secondDeriv
    firstDeriv_memLp := fun k i j ↦ (h.firstDeriv_memLp k i j).neg
    secondDeriv_memLp := fun l k i j ↦ (h.secondDeriv_memLp l k i j).neg
    hasWeakPartialDeriv_value := fun k i j ↦ weakPartial_neg (h.hasWeakPartialDeriv_value k i j)
    hasWeakPartialDeriv_firstDeriv := fun l k i j ↦ weakPartial_neg (h.hasWeakPartialDeriv_firstDeriv l k i j) }

private theorem unit_error_transpose [NeZero d] (a : CoeffOn (cubeDomain (originCube d 0)))
    {σ : ℝ} (hσ : 0 < σ) :
    unitCubeHomogenizationError (1 / 8) .infinity (.finite 2) a.transpose (scalarMatrix σ) =
      unitCubeHomogenizationError (1 / 8) .infinity (.finite 2) a (scalarMatrix σ) := by
  obtain ⟨F, hF⟩ := exists_compatibleTriadicCoeffFamily a
  have hFt : CoeffOn.AEEq ((adjointFamily F).coeffOn (originCube d 0)) a.transpose := by
    rw [adjointFamily_coeffOn]
    exact hF.transpose
  rw [unitCubeHomogenizationError_characterization _ _ _ a.transpose _ _ hFt,
    unitCubeHomogenizationError_characterization _ _ _ a _ _ hF,
    homogenizationErrorOnCube_adjointFamily _ _ _ _ _ hσ]

private theorem unit_sensitivity_arithmetic {b K L D V E : ℝ}
    (hb : 0 ≤ b) (hK : 1 ≤ K) (hL : 0 ≤ L) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hL' : L ≤ K * (1 + b) ^ 2) (hD' : D ≤ b) (hV' : V ≤ b) (hE' : E ^ 2 ≤ b ^ 2) :
    (1 + D * L) ^ (1 / 3 : ℝ) * (E ^ 2 + L * V ^ 2) + D ^ 2 + (min 1 (D * L)) ^ 2 ≤
      (K + 2 * K ^ 2 + 1) * b ^ 2 * (1 + b) ^ 4 := by
  let R := 1 + b
  have hR : 1 ≤ R := le_add_of_nonneg_right hb
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hKR : 1 ≤ K * R ^ 2 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hR)
  have hDL : D * L ≤ b * (K * R ^ 2) := mul_le_mul hD' hL' hL hb
  have hfac : (1 + D * L) ^ (1 / 3 : ℝ) ≤ K * R := by
    have h : 1 + D * L ≤ (K * R) ^ 3 := calc
      _ ≤ K * R ^ 2 + b * (K * R ^ 2) := add_le_add hKR hDL
      _ = K * R ^ 3 := by dsimp [R]; ring
      _ ≤ K ^ 3 * R ^ 3 := mul_le_mul_of_nonneg_right (by
        calc
          K = K * 1 := (mul_one K).symm
          _ ≤ K * K ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK) hK₀
          _ = K ^ 3 := by ring) (pow_nonneg hR₀ _)
      _ = _ := (mul_pow ..).symm
    refine (Real.rpow_le_rpow (by positivity) h (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (mul_nonneg hK₀ hR₀)]
    norm_num
  have hR₄ : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hR₃ : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hR₁ : R ≤ R ^ 4 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hR (by decide : (1 : ℕ) ≤ 4))
  have hterm₁ : (1 + D * L) ^ (1 / 3 : ℝ) * E ^ 2 ≤ (K * b ^ 2) * R ^ 4 := calc
    _ ≤ (K * R) * b ^ 2 := mul_le_mul hfac hE' (sq_nonneg _) (by positivity)
    _ = (K * b ^ 2) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR₁ (by positivity)
  have hterm₂ : (1 + D * L) ^ (1 / 3 : ℝ) * (L * V ^ 2) ≤ (K ^ 2 * b ^ 2) * R ^ 4 := calc
    _ ≤ (K * R) * ((K * R ^ 2) * b ^ 2) :=
      mul_le_mul hfac (mul_le_mul hL' (pow_le_pow_left₀ hV hV' 2) (sq_nonneg _) (by positivity))
        (by positivity) (by positivity)
    _ = (K ^ 2 * b ^ 2) * R ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR₃ (by positivity)
  have hterm₃ : D ^ 2 ≤ b ^ 2 * R ^ 4 :=
    (pow_le_pow_left₀ hD hD' 2).trans (le_mul_of_one_le_right (sq_nonneg _) hR₄)
  have hterm₄ : (min 1 (D * L)) ^ 2 ≤ (K ^ 2 * b ^ 2) * R ^ 4 :=
    (pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg hD hL)) ((min_le_right ..).trans hDL) 2)
      |>.trans_eq (by ring)
  rw [mul_add]
  exact (add_le_add (add_le_add (add_le_add hterm₁ hterm₂) hterm₃) hterm₄).trans_eq (by ring)

private theorem unit_scalar_perturb_le [NeZero d] (hDim : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffOn (cubeDomain (originCube d 0))) (h : UnitCubeSkewW2Infinity d)
      (σ b : ℝ), 0 < σ → 0 ≤ b →
      unitCubeHomogenizationError (1 / 8) .infinity (.finite 2) a (scalarMatrix σ) ≤ b →
      σ⁻¹ * h.gradientW1Infinity ≤ b → σ⁻¹ * h.valueL2 ≤ b →
      ∀ e : Vec d, vecNorm e = 1 →
        responseJ _ (perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1)
          ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) ≤ C * b ^ 2 * (1 + b) ^ 4 := by
  obtain ⟨C, hC, hmain⟩ :=
    Algsuperdiff.Section24.Sensitivity.Provider.ResponseUnconditional.responseJ_sensitivity_unconditional hDim
  obtain ⟨K, _, hEll⟩ := Prelim.coarseEllipticity_le_homogenizationError d
  let K' := max 1 K
  have hK' : 1 ≤ K' := le_max_left ..
  have hK'₀ : 0 ≤ K' := zero_le_one.trans hK'
  refine ⟨C * (K' + 2 * K' ^ 2 + 1), by positivity, ?_⟩
  intro a h σ b hσ hb hE hD hV e he
  let Q := originCube d 0
  let ell := unitCubeLambda (1 / 8) (.finite 2) a
  let L := σ * ell⁻¹
  let D := σ⁻¹ * h.gradientW1Infinity
  let V := σ⁻¹ * h.valueL2
  let E := unitCubeHomogenizationError (1 / 8) (.finite 2) (.finite 2) a (scalarMatrix σ)
  obtain ⟨F, hF⟩ := exists_compatibleTriadicCoeffFamily a
  have hell : 0 < ell := unitCubeLambda_pos a (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible])
  have hL : 0 ≤ L := mul_nonneg hσ.le (inv_nonneg.2 hell.le)
  have hD₀ : 0 ≤ D := mul_nonneg (inv_nonneg.2 hσ.le) (gradientW1Infinity_nonneg h)
  have hV₀ : 0 ≤ V := mul_nonneg (inv_nonneg.2 hσ.le) ENNReal.toReal_nonneg
  have hE₀ : 0 ≤ unitCubeHomogenizationError (1 / 8) .infinity (.finite 2) a (scalarMatrix σ) := by
    rw [unitCubeHomogenizationError_characterization _ _ _ a _ F hF]
    exact Algsuperdiff.Section4.Support.homogenizationErrorOnCube_infinity_two_nonneg' Q
      (s := 1 / 8) (by norm_num) F (scalarMatrix σ)
  have hExt : E ^ 2 ≤ b ^ 2 := by
    have hs := Algsuperdiff.Section4.Support.homogenizationErrorOnCube_two_two_sq_le_infinity_two_sq
      Q (s := 1 / 8) (by norm_num) F (scalarMatrix σ)
    rw [← unitCubeHomogenizationError_characterization _ _ _ a _ F hF,
        ← unitCubeHomogenizationError_characterization _ _ _ a _ F hF] at hs
    exact hs.trans (pow_le_pow_left₀ hE₀ hE 2)
  have hLex : L ≤ K' * (1 + b) ^ 2 := by
    have hL' := (le_max_right _ _).trans (hEll Q F (1 / 8) σ (by norm_num) hσ)
    rw [← unitCubeLambda_characterization _ _ a F hF,
      ← unitCubeHomogenizationError_characterization _ _ _ a _ F hF] at hL'
    exact hL'.trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (add_nonneg zero_le_one hE₀) (add_le_add le_rfl hE) 2)
      (sq_nonneg _) hK'₀)
  have H := hmain a h (1 / 8) (1 / 8) 1 σ e (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos hσ he
  norm_num at H
  simp only [← inv_pow] at H
  have hDL : h.gradientW1Infinity * ell⁻¹ = D * L := by
    dsimp only [D, L]
    field_simp
  have hEq : C * ((1 + D * L) ^ (1 / 3 : ℝ) * (E ^ 2 + L * V ^ 2) + D ^ 2 +
        (min 1 (D * L)) ^ 2) =
      C * (1 + h.gradientW1Infinity * ell⁻¹) ^ (1 / 3 : ℝ) * E ^ 2 +
      C * σ * ell⁻¹ * (1 + h.gradientW1Infinity * ell⁻¹) ^ (1 / 3 : ℝ) * (σ⁻¹ ^ 2 * h.valueL2 ^ 2) +
      C * σ⁻¹ ^ 2 * h.gradientW1Infinity ^ 2 +
      C * (min 1 (h.gradientW1Infinity * ell⁻¹)) ^ 2 := by
    rw [hDL]
    dsimp only [D, L, V]
    ring
  refine H.trans ?_
  rw [← hEq]
  exact (mul_le_mul_of_nonneg_left
    (unit_sensitivity_arithmetic hb hK' hL hD₀ hV₀ hLex hD hV hExt) hC.le).trans_eq (by ring)

/-- Both directional response maxima of the perturbed coefficient are bounded
by the same unit-cube sensitivity estimate at (s=t=1/8). -/
theorem exists_unit_atom_perturb_le [NeZero d] (hDim : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffOn (cubeDomain (originCube d 0))) (h : UnitCubeSkewW2Infinity d)
      (σ b : ℝ), 0 < σ → 0 ≤ b →
      unitCubeHomogenizationError (1 / 8) .infinity (.finite 2) a (scalarMatrix σ) ≤ b →
      σ⁻¹ * h.gradientW1Infinity ≤ b → σ⁻¹ * h.valueL2 ≤ b →
      homogenizationAtom (openCubeSet (originCube d 0))
        (perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1).toCoeffField σ ≤ C * b ^ 2 * (1 + b) ^ 4 := by
  obtain ⟨C, hC, hbranch⟩ := unit_scalar_perturb_le hDim
  refine ⟨C, hC, fun a h σ b hσ hb hE hD hV ↦ ?_⟩
  let a' := perturbCoeffOn _ a h.toLInfSkewMatrixFieldOn 1
  let h' := negUnitSkew h
  have hD' : h'.gradientW1Infinity = h.gradientW1Infinity := by
    have h₁ : (fun x ↦ matrixDerivativeNorm (h'.firstDeriv x)) =
        (fun x ↦ matrixDerivativeNorm (h.firstDeriv x)) :=
      funext fun x ↦ derivativeNorm_neg (h.firstDeriv x)
    have h₂ : (fun x ↦ matrixSecondDerivativeNorm (h'.secondDeriv x)) =
        (fun x ↦ matrixSecondDerivativeNorm (h.secondDeriv x)) :=
      funext fun x ↦ secondDerivativeNorm_neg (h.secondDeriv x)
    unfold UnitCubeSkewW2Infinity.gradientW1Infinity
    rw [h₁, h₂]
  have hV' : h'.valueL2 = h.valueL2 := by
    simp only [UnitCubeSkewW2Infinity.valueL2, h', negUnitSkew, Pi.neg_apply, matrixNorm_neg]
  have hEq : CoeffOn.AEEq a'.transpose (perturbCoeffOn _ a.transpose h'.toLInfSkewMatrixFieldOn 1) := by
    filter_upwards [h.toLInfSkewMatrixFieldOn.2] with x hx
    have hT : matTranspose (h.toLInfSkewMatrixFieldOn.1.1 x) = -h.toLInfSkewMatrixFieldOn.1.1 x := by
      ext i j
      have hh := congrFun (congrFun hx i) j
      simp only [symmPart, Matrix.zero_apply] at hh
      change h.toLInfSkewMatrixFieldOn.1.1 x j i = -h.toLInfSkewMatrixFieldOn.1.1 x i j
      linarith only [hh]
    change matTranspose (a'.toCoeffField x) =
      (perturbCoeffOn _ a.transpose h'.toLInfSkewMatrixFieldOn 1).toCoeffField x
    rw [show a'.toCoeffField x = _ from perturbCoeffOn_toCoeffField_apply ..,
      perturbCoeffOn_toCoeffField_apply, one_smul, one_smul]
    change (a.toCoeffField x + h.toLInfSkewMatrixFieldOn.1.1 x).transpose = _
    rw [Matrix.transpose_add, show (h.toLInfSkewMatrixFieldOn.1.1 x).transpose = _ from hT]
    rfl
  unfold homogenizationAtom
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨c, hc, e, he, rfl⟩
  have hu : vecNorm e = 1 := by
    rwa [← vecNorm_sq_eq_vecNormSq, pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero] at he
  rcases hc with rfl | rfl
  · exact (book_responseJ_eq_ResponseJ _ a' _ _).symm.trans_le
      (hbranch a h σ b hσ hb hE hD hV e hu)
  · exact (book_responseJ_eq_ResponseJ _ a'.transpose _ _).symm.trans_le
      ((responseJ_eq_ofAEEq hEq _ _).trans_le
        (hbranch a.transpose h' σ b hσ hb ((unit_error_transpose a hσ).trans_le hE)
          (by rwa [hD']) (by rwa [hV']) e hu))

end AZCondensed.Necas
