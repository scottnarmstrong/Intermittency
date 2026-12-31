module

public import IntermittentField.Exponents.Projections.Face
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.CompareNorms
import IntermittentField.Inviscid.Cells.Diff

/-!
# Cancellation on the descendant grid

On each refinement step, subtract the parent average of the test function.
The remaining coefficient is bounded by the Lipschitz constant times the parent side.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal NNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

private theorem incLower_openCubeSet_dist (Q : TriadicCube d) {x y : Vec d}
    (hx : x ∈ openCubeSet Q) (hy : y ∈ openCubeSet Q) : dist x y ≤ cubeScaleFactor Q := by
  rw [openCubeSet_eq_cube, mem_cube_iff_norm_sub_lt] at hx hy
  rw [dist_eq_norm, ← sub_sub_sub_cancel_right x y ((3 : ℝ) ^ Q.scale • fun i ↦ (Q.index i : ℝ))]
  exact (norm_sub_le _ _).trans (by
    change ‖_‖ + ‖_‖ ≤ (3 : ℝ) ^ Q.scale
    linarith only [hx, hy])

private theorem incLower_cubeSet_integrable (Q : TriadicCube d) {f : Vec d → ℝ} (hf : Continuous f) :
    IntegrableOn f (cubeSet Q) volume := by
  rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, openCubeSet_eq_cube]
  exact integrableOn_cube hf

private theorem incLower_integrable_normalized (Q : TriadicCube d) {f : Vec d → ℝ}
    (hf : Continuous f) : Integrable f (normalizedCubeMeasure Q) := by
  rw [normalizedCubeMeasure_eq_smul_openCubeSet]
  apply Integrable.smul_measure
  · rw [openCubeSet_eq_cube]; exact integrableOn_cube hf
  · refine ENNReal.inv_ne_top.mpr ?_
    intro hz
    have hp := cubeVolume_pos Q
    rw [← volume_openCubeSet_toReal, hz, ENNReal.toReal_zero] at hp
    exact (lt_irrefl 0) hp

private theorem incLower_average_sub_value_le (Q : TriadicCube d) {w : Vec d → ℝ} {K : ℝ≥0}
    (hw : LipschitzWith K w) {x : Vec d} (hx : x ∈ openCubeSet Q) :
    |cubeAverage Q w - w x| ≤ (K : ℝ) * cubeScaleFactor Q := by
  simp only [cubeAverage_eq_integral_normalizedCubeMeasure]
  have : IsProbabilityMeasure (normalizedCubeMeasure Q) := ⟨normalizedCubeMeasure_apply_univ Q⟩
  have hc (z : ℝ) : ∫ _ : Vec d, z ∂normalizedCubeMeasure Q = z := by simp
  rw [← hc (w x), ← integral_sub (incLower_integrable_normalized _ hw.continuous) (integrable_const _),
    integral_normalizedCubeMeasure_eq_volumeAverage]
  apply ivcells_abs_volumeAverage_le (isBounded_openCubeSet Q) (by unfold cubeScaleFactor; positivity)
  intro y hy
  simpa only [Real.dist_eq] using (hw.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (incLower_openCubeSet_dist Q hy hx) K.coe_nonneg)

private theorem incLower_average_sub_average_le (Q R : TriadicCube d)
    (hRQ : openCubeSet R ⊆ openCubeSet Q) {w : Vec d → ℝ} {K : ℝ≥0}
    (hw : LipschitzWith K w) : |cubeAverage R w - cubeAverage Q w| ≤ (K : ℝ) * cubeScaleFactor Q := by
  simp only [cubeAverage_eq_integral_normalizedCubeMeasure]
  have : IsProbabilityMeasure (normalizedCubeMeasure R) := ⟨normalizedCubeMeasure_apply_univ R⟩
  have hc (z : ℝ) : ∫ _ : Vec d, z ∂normalizedCubeMeasure R = z := by simp
  rw [← hc (∫ x, w x ∂normalizedCubeMeasure Q),
    ← integral_sub (incLower_integrable_normalized _ hw.continuous) (integrable_const _), integral_normalizedCubeMeasure_eq_volumeAverage]
  apply ivcells_abs_volumeAverage_le (isBounded_openCubeSet R) (by unfold cubeScaleFactor; positivity)
  intro y hy
  rw [abs_sub_comm, ← cubeAverage_eq_integral_normalizedCubeMeasure]
  exact incLower_average_sub_value_le Q hw (hRQ hy)

/-- Subtracting the test mean leaves an error bounded by the test oscillation times
a uniform bound on the paired function. -/
private theorem incLower_cubeAverage_pairing_error (Q : TriadicCube d) {w F : Vec d → ℝ} {K : ℝ≥0}
    (hw : LipschitzWith K w) (hF : Continuous F) {B : ℝ} (hB : 0 ≤ B)
    (hFB : ∀ x ∈ openCubeSet Q, |F x| ≤ B) :
    |cubeAverage Q (fun x ↦ w x * F x) - cubeAverage Q w * cubeAverage Q F| ≤
      (K : ℝ) * cubeScaleFactor Q * B := by
  simp only [cubeAverage_eq_integral_normalizedCubeMeasure]
  rw [← integral_const_mul, ← integral_sub
    (incLower_integrable_normalized Q (show Continuous (fun x ↦ w x * F x) from hw.continuous.mul hF))
    (incLower_integrable_normalized Q (show Continuous (fun x ↦ _ * F x) from continuous_const.mul hF)),
    integral_normalizedCubeMeasure_eq_volumeAverage]
  apply ivcells_abs_volumeAverage_le (isBounded_openCubeSet Q) (by unfold cubeScaleFactor; positivity)
  intro x hx
  rw [← sub_mul, abs_mul, abs_sub_comm, ← cubeAverage_eq_integral_normalizedCubeMeasure]
  exact mul_le_mul (incLower_average_sub_value_le Q hw hx) (hFB x hx) (abs_nonneg _) (by unfold cubeScaleFactor; positivity)

private theorem incLower_descendants_abs_le (Q : TriadicCube d) (j : ℕ)
    (F : TriadicCube d → ℝ) :
    |descendantsAverage Q j F| ≤ descendantsAverage Q j (fun R ↦ |F R|) := by
  unfold descendantsAverage
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((descendantsAtDepth Q j).card : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem incLower_descendants_sub (Q : TriadicCube d) (j : ℕ)
    (F G : TriadicCube d → ℝ) :
    descendantsAverage Q j F - descendantsAverage Q j G =
      descendantsAverage Q j (fun R ↦ F R - G R) := by
  simp only [descendantsAverage, Finset.sum_sub_distrib, mul_sub]

/-- At finite depth, the weighted pairing is controlled by the geometric sum of descendant
means and a remainder proportional to the finest side length. -/
theorem incLower_cubeAverage_pairing_le (Q : TriadicCube d) {w F : Vec d → ℝ} {K : ℝ≥0}
    (hw : LipschitzWith K w) (hw₁ : ∀ x, |w x| ≤ 1) (hF : Continuous F)
    {B : ℝ} (hB : 0 ≤ B) (hFB : ∀ x ∈ openCubeSet Q, |F x| ≤ B) (J : ℕ) :
    |cubeAverage Q (fun x ↦ w x * F x)| ≤
      (1 + 3 * (K : ℝ) * cubeScaleFactor Q) *
        (∑ s ∈ Finset.range (J + 1), (1 / 3 : ℝ) ^ s *
          descendantsAverage Q s (fun R ↦ |cubeAverage R F|)) +
      (K : ℝ) * (cubeScaleFactor Q / 3 ^ J) * B := by
  let A (j : ℕ) := descendantsAverage Q j (fun R ↦ cubeAverage R w * cubeAverage R F)
  let M (j : ℕ) := descendantsAverage Q j (fun R ↦ |cubeAverage R F|)
  let D := 1 + 3 * (K : ℝ) * cubeScaleFactor Q
  have hD₀ : 0 ≤ 3 * (K : ℝ) * cubeScaleFactor Q := by unfold cubeScaleFactor; positivity
  have hM (j : ℕ) : 0 ≤ M j := descendantsAverage_nonneg _ _ _ fun _ _ ↦ abs_nonneg _
  have hscale {S : TriadicCube d} {j : ℕ} (hS : S ∈ descendantsAtDepth Q j) :
      cubeScaleFactor S = cubeScaleFactor Q / 3 ^ j := by
    rw [cubeScaleFactor, scale_eq_sub_of_mem_descendantsAtDepth hS, zpow_sub₀ (by norm_num),
      zpow_natCast]
    rfl
  have hstep (j : ℕ) : |A (j + 1) - A j| ≤
      ((K : ℝ) * (cubeScaleFactor Q / 3 ^ j)) * M (j + 1) := by
    have hsplit (S : TriadicCube d) :
        descendantsAverage S 1 (fun R ↦ cubeAverage R w * cubeAverage R F) -
            cubeAverage S w * cubeAverage S F =
          descendantsAverage S 1 (fun R ↦ (cubeAverage R w - cubeAverage S w) * cubeAverage R F) := by
      conv_lhs =>
        arg 2
        rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn S 1 F
          (incLower_cubeSet_integrable S hF), ← descendantsAverage_mul_left]
      rw [incLower_descendants_sub]
      simp only [sub_mul]
    dsimp only [A]
    rw [descendantsAverage_succ_eq_descendantsAverage_descendantsAverage, incLower_descendants_sub]
    refine (incLower_descendants_abs_le _ _ _).trans ?_
    dsimp only [M]
    rw [descendantsAverage_succ_eq_descendantsAverage_descendantsAverage, ← descendantsAverage_mul_left]
    refine descendantsAverage_le_descendantsAverage Q j fun S hS ↦ ?_
    rw [hsplit, ← descendantsAverage_mul_left, ← hscale hS]
    refine (incLower_descendants_abs_le _ _ _).trans (descendantsAverage_le_descendantsAverage S 1 ?_)
    intro R hR
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (incLower_average_sub_average_le S R (openCubeSet_subset_of_mem_descendantsAtDepth hR) hw)
      (abs_nonneg _)
  have hA (j : ℕ) : |A j| ≤ D * ∑ s ∈ Finset.range (j + 1), (1 / 3 : ℝ) ^ s * M s := by
    induction j with
    | zero =>
      have hwQ : |cubeAverage Q w| ≤ 1 := by
        rw [cubeAverage_eq_integral_normalizedCubeMeasure, integral_normalizedCubeMeasure_eq_volumeAverage]
        exact ivcells_abs_volumeAverage_le (isBounded_openCubeSet Q) zero_le_one fun x _ ↦ hw₁ x
      have hd : 1 ≤ D := le_add_of_nonneg_right hD₀
      have hh := (mul_le_mul_of_nonneg_right hwQ (abs_nonneg (cubeAverage Q F))).trans
        (mul_le_mul_of_nonneg_right hd (abs_nonneg (cubeAverage Q F)))
      simpa [A, M, descendantsAverage, abs_mul] using hh
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hconv : (K : ℝ) * (cubeScaleFactor Q / 3 ^ j) =
          (3 * (K : ℝ) * cubeScaleFactor Q) * (1 / 3 : ℝ) ^ (j + 1) := by
        rw [one_div, inv_pow, pow_succ]
        field_simp
      calc
        |A (j + 1)| ≤ |A j| + |A (j + 1) - A j| := by
          simpa only [add_sub_cancel] using abs_add_le (A j) (A (j + 1) - A j)
        _ ≤ _ := by
          refine add_le_add ih ((hstep j).trans ?_)
          rw [hconv, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith)
            (mul_nonneg (by positivity) (hM _))
  have herr : |cubeAverage Q (fun x ↦ w x * F x) - A J| ≤
      (K : ℝ) * (cubeScaleFactor Q / 3 ^ J) * B := by
    dsimp only [A]
    rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q J (fun x ↦ w x * F x)
      (incLower_cubeSet_integrable Q (hw.continuous.mul hF)), incLower_descendants_sub]
    refine (incLower_descendants_abs_le _ _ _).trans ?_
    rw [← descendantsAverage_const_eq Q J ((K : ℝ) * (cubeScaleFactor Q / 3 ^ J) * B)]
    refine descendantsAverage_le_descendantsAverage Q J fun S hS ↦ ?_
    rw [← hscale hS]
    exact incLower_cubeAverage_pairing_error S hw hF hB fun x hx ↦
      hFB x (openCubeSet_subset_of_mem_descendantsAtDepth hS hx)
  calc
    |cubeAverage Q (fun x ↦ w x * F x)| ≤ |A J| + |cubeAverage Q (fun x ↦ w x * F x) - A J| := by
      simpa only [add_sub_cancel] using abs_add_le (A J) (cubeAverage Q (fun x ↦ w x * F x) - A J)
    _ ≤ _ := add_le_add (hA J) herr

end

end IntermittentField
