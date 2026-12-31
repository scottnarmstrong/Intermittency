module

public import Homogenization.Multiscale.Projection
public import Homogenization.Multiscale.NormalizedNorms
import Homogenization.Geometry.CubeMetric
import Homogenization.Sobolev.Fractional.CongruenceAE
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Uniform approximation by nested triadic averages -/

public section

namespace SpontaneousStochasticity.BlockDuality

open Homogenization MeasureTheory
open scoped ENNReal NNReal

theorem block_ae_cubeSet {d : ℕ} (Q : Homogenization.TriadicCube d) :
    ∀ᵐ x ∂normalizedCubeMeasure Q, x ∈ cubeSet Q := by
  apply Gagliardo.ae_normalizedCubeMeasure_iff.mpr
  exact ae_restrict_mem (measurableSet_cubeSet Q)

private theorem blockMeasure_real_univ {d : ℕ} (Q : Homogenization.TriadicCube d) :
    (normalizedCubeMeasure Q).real Set.univ = 1 := by
  rw [Measure.real, normalizedCubeMeasure_apply_univ, ENNReal.toReal_one]

private theorem block_average_abs_le {d : ℕ} (Q : Homogenization.TriadicCube d)
    {φ : Vec d → ℝ} {M : ℝ} (hφ : ∀ x ∈ cubeSet Q, |φ x| ≤ M) :
    |cubeAverage Q φ| ≤ M := by
  rw [cubeAverage_eq_integral_normalizedCubeMeasure, ← Real.norm_eq_abs]
  simpa only [blockMeasure_real_univ, mul_one] using
    (norm_integral_le_of_norm_le_const
      ((block_ae_cubeSet Q).mono fun x hx => (Real.norm_eq_abs _).trans_le (hφ x hx)))

private theorem block_average_sub_le {d : ℕ} (R : Homogenization.TriadicCube d)
    {K : ℝ≥0} {φ : Vec d → ℝ} (hφ : LipschitzWith K φ) {x : Vec d} (hx : x ∈ cubeSet R) :
    |cubeAverage R φ - φ x| ≤ (K : ℝ) * cubeScaleFactor R := by
  have hint : IntegrableOn φ (cubeSet R) volume :=
    (hφ.continuous.continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedBall (cubeCenter R) (cubeRadius R))).mono_set
        (cubeSet_subset_closedBall R)
  have hn : Integrable φ (normalizedCubeMeasure R) :=
    hint.smul_measure ENNReal.ofReal_ne_top
  have havg : cubeAverage R φ - φ x = cubeAverage R (fun y => φ y - φ x) := by
    simp only [cubeAverage_eq_integral_normalizedCubeMeasure,
      integral_sub hn (integrable_const _), integral_const, blockMeasure_real_univ, one_smul]
  rw [havg]
  apply block_average_abs_le
  intro y hy
  rw [← Real.norm_eq_abs, ← dist_eq_norm]
  refine (hφ.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  have hx' := Metric.mem_closedBall.mp (cubeSet_subset_closedBall R hx)
  have hy' := Metric.mem_closedBall.mp (cubeSet_subset_closedBall R hy)
  rw [cubeScaleFactor_eq_two_mul_cubeRadius]
  linarith only [dist_triangle_right y x (cubeCenter R), hx', hy']

/-- The uniform error on a cube at depth `j`. -/
theorem blockProjection_sub_le {d : ℕ} (Q : Homogenization.TriadicCube d)
    {K : ℝ≥0} {φ : Vec d → ℝ} (hφ : LipschitzWith K φ)
    (j : ℕ) {x : Vec d} (hx : x ∈ cubeSet Q) :
    |cubeProjection Q j φ x - φ x| ≤ (K : ℝ) * cubeScaleFactor Q / (3 : ℝ) ^ j := by
  obtain ⟨R, hR, hxR⟩ := exists_mem_descendantsAtDepth_of_mem_cubeSet j hx
  rw [cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth φ hR hxR]
  have hscale : cubeScaleFactor R = cubeScaleFactor Q / (3 : ℝ) ^ j := by
    rw [cubeScaleFactor, scale_eq_sub_of_mem_descendantsAtDepth hR,
      zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
    rfl
  simpa only [hscale, mul_div_assoc] using block_average_sub_le R hφ hxR

/-- Positive depths represent precisely the increments below the base scale. -/
theorem blockIncrement_succ_abs_le {d : ℕ} (Q : Homogenization.TriadicCube d)
    {K : ℝ≥0} {φ : Vec d → ℝ} (hφ : LipschitzWith K φ)
    (j : ℕ) {x : Vec d} (hx : x ∈ cubeSet Q) :
    |cubeIncrement Q (j + 1) φ x| ≤
      4 * (K : ℝ) * cubeScaleFactor Q / (3 : ℝ) ^ (j + 1) := by
  rw [cubeIncrement_succ]
  change |cubeProjection Q (j + 1) φ x - cubeProjection Q j φ x| ≤ _
  calc
    _ ≤ |cubeProjection Q (j + 1) φ x - φ x| + |cubeProjection Q j φ x - φ x| := by
      simpa only [abs_sub_comm (φ x)] using
        abs_sub_le (cubeProjection Q (j + 1) φ x) (φ x) (cubeProjection Q j φ x)
    _ ≤ _ + _ := add_le_add (blockProjection_sub_le Q hφ (j + 1) hx)
      (blockProjection_sub_le Q hφ j hx)
    _ = _ := by
      rw [pow_succ, div_mul_eq_div_div]
      ring

/-- The base term is bounded by the supremum of the test on the parent. -/
theorem blockIncrement_zero_abs_le {d : ℕ} (Q : Homogenization.TriadicCube d)
    {φ : Vec d → ℝ} {M : ℝ} (hφ : ∀ x ∈ cubeSet Q, |φ x| ≤ M)
    {x : Vec d} (hx : x ∈ cubeSet Q) : |cubeIncrement Q 0 φ x| ≤ M := by
  rw [cubeIncrement_zero, cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth φ
    (show Q ∈ descendantsAtDepth Q 0 by simp) hx]
  exact block_average_abs_le Q hφ

/-- Every increment is constant on the tiles at its own depth. -/
theorem blockIncrement_eqOn_tile {d : ℕ} {Q R : Homogenization.TriadicCube d}
    {j : ℕ} (φ : Vec d → ℝ) (hR : R ∈ descendantsAtDepth Q j) :
    ∃ c : ℝ, Set.EqOn (cubeIncrement Q j φ) (fun _ => c) (cubeSet R) := by
  cases j with
  | zero =>
    exact ⟨cubeAverage R φ, fun _ hx =>
      cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth φ hR hx⟩
  | succ j =>
    obtain ⟨S, hS, hRS⟩ := mem_descendantsAtDepth_succ_iff.mp hR
    exact ⟨cubeAverage R φ - cubeAverage S φ, fun _ hx =>
      cubeIncrement_eq_sub_cubeAverage_of_mem_descendantsAtDepth φ hR hS hx
        (cubeSet_subset_of_mem_childCubes hRS hx)⟩

end SpontaneousStochasticity.BlockDuality
