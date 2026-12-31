module

public import IntermittentField.Exponents.Projections.Face
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Moment estimates for the lower bound

Jensen bounds the localized increment pairing by the cube moment. Finite
Minkowski combines the scale terms after averaging over the coarse cells.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions

namespace IntermittentField

variable {d : ℕ}

/-- A test bounded by one pairs with a continuous function by at most its cube moment. -/
theorem incLower_abs_test_average_le (Q : TriadicCube d) {w F : Vec d → ℝ}
    (hw : Continuous w) (hw₁ : ∀ x, |w x| ≤ 1) (hF : Continuous F)
    {p : ℝ} (hp : 1 ≤ p) :
    |cubeAverage Q (fun x ↦ w x * F x)| ≤
      (cubeAverage Q (fun x ↦ |F x| ^ p)) ^ (1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hi {f : Vec d → ℝ} (hf : Continuous f) : IntegrableOn f (cubeSet Q) volume := by
    rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, openCubeSet_eq_cube]
    exact integrableOn_cube hf
  have hdom : |cubeAverage Q (fun x ↦ w x * F x)| ≤ cubeAverage Q (fun x ↦ |F x|) := by
    rw [cubeAverage, abs_mul, abs_of_nonneg (inv_nonneg.mpr (cubeVolume_nonneg Q)), cubeAverage]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (cubeVolume_nonneg Q))
    refine abs_integral_le_integral_abs.trans (integral_mono ((hi (hw.mul hF)).abs) (hi hF.abs) ?_)
    intro x
    change |w x * F x| ≤ |F x|
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hw₁ x) (abs_nonneg _)).trans_eq (one_mul _)
  have hc : Continuous (fun t : ℝ ↦ t ^ p) := Real.continuous_rpow_const hp₀.le
  have hn : volume (cubeSet Q) ≠ 0 := by
    intro hz
    have hh := cubeVolume_pos Q
    rw [← volume_cubeSet_toReal, hz, ENNReal.toReal_zero] at hh
    exact (lt_irrefl 0) hh
  have hj := (convexOn_rpow hp).map_set_average_le hc.continuousOn isClosed_Ici hn
    (volume_cubeSet_lt_top Q).ne (Filter.Eventually.of_forall (fun x ↦ abs_nonneg (F x)))
    (hi hF.abs) (hi (hc.comp hF.abs))
  simp only [← cubeAverage_eq_setAverage_cubeSet] at hj
  have hpos : 0 ≤ cubeAverage Q (fun x ↦ |F x|) := (abs_nonneg _).trans hdom
  calc
    _ ≤ cubeAverage Q (fun x ↦ |F x|) := hdom
    _ = ((cubeAverage Q (fun x ↦ |F x|)) ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul hpos, mul_one_div_cancel hp₀.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) hj (by positivity)

private theorem incLower_descendants_minkowski (Q : TriadicCube d) (j : ℕ) {p : ℝ} (hp : 1 ≤ p)
    {F G : TriadicCube d → ℝ}
    (hF : ∀ R, 0 ≤ F R) (hG : ∀ R, 0 ≤ G R) :
    (descendantsAverage Q j (fun R ↦ (F R + G R) ^ p)) ^ (1 / p) ≤
      (descendantsAverage Q j (fun R ↦ F R ^ p)) ^ (1 / p) +
      (descendantsAverage Q j (fun R ↦ G R ^ p)) ^ (1 / p) := by
  let D := descendantsAtDepth Q j
  have hc : 0 ≤ ((D.card : ℝ)⁻¹) := by positivity
  have hnr (f : TriadicCube d → ℝ) (hf : ∀ R, 0 ≤ f R) :
      (descendantsAverage Q j (fun R ↦ f R ^ p)) ^ (1 / p) =
        ((D.card : ℝ)⁻¹) ^ (1 / p) * (∑ R ∈ D, f R ^ p) ^ (1 / p) := by
    unfold descendantsAverage
    exact Real.mul_rpow hc (Finset.sum_nonneg fun R _ ↦ Real.rpow_nonneg (hf R) _)
  rw [hnr _ (fun R ↦ add_nonneg (hF R) (hG R)), hnr _ hF, hnr _ hG, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (Real.Lp_add_le_of_nonneg (s := D) hp (fun R _ ↦ hF R) (fun R _ ↦ hG R))
    (Real.rpow_nonneg hc _)

/-- Finite Minkowski for nonnegative functions on the descendant grid, with an initial term. -/
theorem incLower_descendants_moment_le_sum {ι : Type*} (S : Finset ι) (Q : TriadicCube d)
    (j : ℕ) {p : ℝ} (hp : 1 ≤ p) (F : TriadicCube d → ℝ) (G : ι → TriadicCube d → ℝ)
    (hF : ∀ R, 0 ≤ F R) (hG : ∀ i R, 0 ≤ G i R) :
    (descendantsAverage Q j (fun R ↦ (F R + ∑ i ∈ S, G i R) ^ p)) ^ (1 / p) ≤
      (descendantsAverage Q j (fun R ↦ F R ^ p)) ^ (1 / p) +
      ∑ i ∈ S, (descendantsAverage Q j (fun R ↦ G i R ^ p)) ^ (1 / p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    have he (R : TriadicCube d) : F R + (G i R + ∑ t ∈ T, G t R) =
        (F R + ∑ t ∈ T, G t R) + G i R := by ac_rfl
    simp_rw [he]
    refine (incLower_descendants_minkowski Q j hp
      (fun R ↦ add_nonneg (hF R) (Finset.sum_nonneg fun t _ ↦ hG t R)) (hG i)).trans ?_
    linarith only [ih]

end IntermittentField
