module

public import Algsuperdiff.Section24.Sensitivity.Vocabulary
import Algsuperdiff.Frozen.Section24.ResponseJSensitivityUnconditional
import Algsuperdiff.Section24.UnitCubeMultiscale.CompatibleFamily

/-! # The response bound for the recentered skew perturbation -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Section24 Homogenization Homogenization.Book.Ch02

private theorem omission_perturbed_response_scalar
    {C H L V G D : ℝ} (hC : 0 < C) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hV₀ : 0 ≤ V) (hG₀ : 0 ≤ G) (hV : V ≤ H) (hG : G ≤ H) :
    C * (1 + G * L) * D ^ 2 +
      C * L * (1 + G * L) * V ^ 2 + C * G ^ 2 + C * min 1 (G * L) ^ 2 ≤
        (4 * C) * (1 + H * L) * (D ^ 2 + (1 + L) ^ 2 * H ^ 2) := by
  let A := 1 + H * L
  let T := (1 + L) ^ 2 * H ^ 2
  have hA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg hH hL)
  have hT : 0 ≤ T := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hAG : 1 + G * L ≤ A :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hG hL)
  have hAG₀ : 0 ≤ 1 + G * L := by positivity
  have hV₂ := pow_le_pow_left₀ hV₀ hV 2
  have hG₂ := pow_le_pow_left₀ hG₀ hG 2
  have hmin : (min 1 (G * L)) ^ 2 ≤ (H * L) ^ 2 :=
    pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg hG₀ hL))
      ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right hG hL)) _
  have hlarge : L ≤ (1 + L) ^ 2 := by nlinarith only [sq_nonneg L, hL]
  have hlarge' : 1 ≤ (1 + L) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right hL)
  have hlarge'' : L ^ 2 ≤ (1 + L) ^ 2 :=
    pow_le_pow_left₀ hL (le_add_of_nonneg_left zero_le_one) _
  have hfirst : C * (1 + G * L) * D ^ 2 ≤ C * A * D ^ 2 := by
    gcongr
  have hsecond : C * L * (1 + G * L) * V ^ 2 ≤ C * A * T := by
    calc
      _ ≤ C * L * A * H ^ 2 := by gcongr
      _ = C * A * (L * H ^ 2) := by ring
      _ ≤ _ := by
        dsimp only [T]
        gcongr
  have hthird : C * G ^ 2 ≤ C * A * T := by
    calc
      _ ≤ C * H ^ 2 := by gcongr
      _ ≤ C * T := by
        dsimp only [T]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (sq_nonneg H) hlarge') hC.le
      _ ≤ _ := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_right (mul_nonneg hC.le hT) hA
  have hfourth : C * min 1 (G * L) ^ 2 ≤ C * A * T := by
    calc
      _ ≤ C * (H * L) ^ 2 := by gcongr
      _ ≤ C * T := by
        rw [mul_pow, mul_comm (H ^ 2)]
        dsimp only [T]
        gcongr
      _ ≤ _ := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_right (mul_nonneg hC.le hT) hA
  have hmain : 0 ≤ C * A * D ^ 2 := by positivity
  calc
    _ ≤ C * A * D ^ 2 + C * A * T + C * A * T + C * A * T :=
      add_le_add (add_le_add (add_le_add hfirst hsecond) hthird) hfourth
    _ ≤ C * A * D ^ 2 + C * A * T + C * A * T + C * A * T +
        (3 * (C * A * D ^ 2) + C * A * T) :=
      le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num) hmain)
        (mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hA)) hT))
    _ = _ := by dsimp only [A, T]; ring

/-- ABK Lemma 2.20 at `μ = 1` and `s = t = 1/4`, in the coordinates
of the unit cube. The dimensionless size `H` bounds the perturbation's
relative value and derivative sizes. The inverse ellipticity is that of the
base field and is normalized by the base scalar `σ`.
See `sections/05-contraction.tex:207–211`. -/
theorem omission_perturbed_response_unit (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : CoeffOn (cubeDomain (originCube d 0))) (h : UnitCubeSkewW2Infinity d)
        (σ H : ℝ), 0 < σ → 0 ≤ H →
        σ⁻¹ * h.valueL2 ≤ H → σ⁻¹ * h.gradientW1Infinity ≤ H →
        let L := σ * (unitCubeLambda (1 / 4) (.finite 2) a)⁻¹
        let D := unitCubeHomogenizationError (1 / 4) (.finite 2) (.finite 2) a (scalarMatrix σ)
        ∀ e : Vec d, vecNorm e = 1 →
          responseJ (cubeDomain (originCube d 0))
            (perturbCoeffOn (cubeDomain (originCube d 0)) a h.toLInfSkewMatrixFieldOn 1)
            ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) ≤
            C * (1 + H * L) * (D ^ 2 + (1 + L) ^ 2 * H ^ 2) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hS⟩ := responseJ_sensitivity_unconditional hd
  refine ⟨4 * C, by positivity, ?_⟩
  intro a h σ H hσ hH hV hG
  let L := σ * (unitCubeLambda (1 / 4) (.finite 2) a)⁻¹
  let D := unitCubeHomogenizationError (1 / 4) (.finite 2) (.finite 2) a (scalarMatrix σ)
  let V := σ⁻¹ * h.valueL2
  let G := σ⁻¹ * h.gradientW1Infinity
  have hlambda : 0 < unitCubeLambda (1 / 4) (.finite 2) a := by
    obtain ⟨F, hF⟩ := Algsuperdiff.Section24.UnitCubeMultiscale.exists_compatibleTriadicCoeffFamily a
    rw [unitCubeLambda_characterization _ _ _ F hF]
    exact lambdaSq_finite_pos _ F (by norm_num) (by norm_num)
  have hL : 0 ≤ L := mul_nonneg hσ.le (inv_nonneg.mpr hlambda.le)
  have hV₀ : 0 ≤ V := mul_nonneg (inv_nonneg.mpr hσ.le) ENNReal.toReal_nonneg
  have hG₀ : 0 ≤ G := by
    dsimp only [G, UnitCubeSkewW2Infinity.gradientW1Infinity]
    exact mul_nonneg (inv_nonneg.mpr hσ.le) (le_max_of_le_left ENNReal.toReal_nonneg)
  have hGL : G * L = h.gradientW1Infinity * (unitCubeLambda (1 / 4) (.finite 2) a)⁻¹ := by
    dsimp only [G, L]
    field_simp
  intro _ _ e he
  have hs := hS a h (1 / 4) (1 / 4) 1 σ e
    (by norm_num) le_rfl (by norm_num) le_rfl zero_lt_one hσ he
  norm_num [Real.rpow_one] at hs
  have hVV : (σ ^ 2)⁻¹ * h.valueL2 ^ 2 = V ^ 2 := by
    rw [← inv_pow, ← mul_pow]
  have hGG : C * (σ ^ 2)⁻¹ * h.gradientW1Infinity ^ 2 = C * G ^ 2 := by
    rw [← inv_pow, mul_assoc, ← mul_pow]
  rw [← hGL, hVV, hGG] at hs
  have hCL : C * σ * (unitCubeLambda (1 / 4) (.finite 2) a)⁻¹ = C * L := by
    exact mul_assoc _ _ _
  rw [hCL] at hs
  exact hs.trans (omission_perturbed_response_scalar (D := D) hC hH hL hV₀ hG₀ hV hG)

end SpontaneousStochasticity.Omit
