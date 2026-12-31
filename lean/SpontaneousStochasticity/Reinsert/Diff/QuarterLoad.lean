module

public import Homogenization.Sobolev.Fractional.EuclideanWsp
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingDefinitions
public import Algsuperdiff.Section4.Support.Dirichlet
import Algsuperdiff.Section4.Provider.Homogenization.HomCGFinalDatum

/-! # The spatial order-one-quarter norm of a localized load -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Homogenization
open Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

/-- On the centered cube, a supremum bound and a (3/4)-Hölder bound
control the normalized (L^2) norm and scaled (1/4) seminorm. -/
theorem reinsertion_quarter_load_of_holder (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (F : Vec d → Vec d) (M K : ℝ),
      0 ≤ M → 0 ≤ K →
      let Q := originCube d m
      let s : FractionalOrder := ⟨1 / 4, by norm_num, by norm_num⟩
      (∀ x ∈ openCubeSet Q, ‖F x‖ ≤ M) →
      HolderSeminormBoundOn (openCubeSet Q) (3 / 4) K F →
      MemCubeEuclideanFullWsp Q s FiniteLpExponent.two F ∧
        eLpNorm (fun x => HilbertVec.ofVec (F x)) 2 (normalizedCubeMeasure Q) +
          ENNReal.ofReal (cubeScaleFactor Q ^ (1 / 4 : ℝ)) *
            cubeEuclideanWspESeminorm Q s FiniteLpExponent.two F ≤
          ENNReal.ofReal (C * (M + cubeScaleFactor Q ^ (3 / 4 : ℝ) * K)) := by
  let A := (d : ℝ) * radialKernelConst d ((d : ℝ) - 1) ^ (2 : ℝ)⁻¹
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ A := by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg
      (radialKernelConst_pos (by linarith only [] : (d : ℝ) - 1 < d)).le _)
  refine ⟨max d A, lt_of_lt_of_le (by linarith only [hd']) (le_max_left _ _), ?_⟩
  intro m F M K hM hK Q s hsup hhol
  have hlo : 0 < (3 / 4 - s.1) * FiniteLpExponent.two.exponent.toReal := by
    norm_num [s, FiniteLpExponent.two_exponent]
  have hhi : (3 / 4 - s.1) * FiniteLpExponent.two.exponent.toReal < (d : ℝ) := by
    norm_num [s, FiniteLpExponent.two_exponent]
    omega
  have hm := memCubeEuclideanFullWsp_of_holder hK (by norm_num) hlo hhi hhol
  refine ⟨hm, ?_⟩
  have hL : eLpNorm (fun x => HilbertVec.ofVec (F x)) 2 (normalizedCubeMeasure Q) ≤
      ENNReal.ofReal ((d : ℝ) * M) := by
    have H := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hm.1.aestronglyMeasurable
      ((ae_mem_openCubeSet Q).mono fun x hx =>
        (HilbertVec.norm_ofVec_le_mul_norm (F x)).trans
          (mul_le_mul_of_nonneg_left (hsup x hx) (Nat.cast_nonneg d)))
    simpa only [normalizedCubeMeasure_apply_univ, ENNReal.one_rpow, one_mul] using H
  have hs : cubeEuclideanWspESeminorm Q s FiniteLpExponent.two F ≤
      ENNReal.ofReal (A * K * cubeScaleFactor Q ^ (1 / 2 : ℝ)) := by
    refine (cubeEuclideanWspESeminorm_le_of_holder hK hlo hhi hhol).trans_eq ?_
    have he : (3 / 4 - s.1) = (1 / 2 : ℝ) := by norm_num [s]
    have hq : FiniteLpExponent.two.exponent.toReal = 2 := by
      simp only [FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat]
    have hb : cgGagliardoBeta d (3 / 4) s.1 2 = (d : ℝ) - 1 := by
      unfold cgGagliardoBeta
      rw [he]
      ring
    rw [hq, hb, he]
    congr 1
    dsimp only [A]
    ring
  refine (add_le_add hL (mul_le_mul_right hs _)).trans ?_
  have hpos := cubeScaleFactor_pos Q
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show cubeScaleFactor Q ^ (1 / 4 : ℝ) *
      (A * K * cubeScaleFactor Q ^ (1 / 2 : ℝ)) =
        A * (cubeScaleFactor Q ^ (3 / 4 : ℝ) * K) by
    rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, Real.rpow_add hpos]
    ring, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end SpontaneousStochasticity.Reinsert
