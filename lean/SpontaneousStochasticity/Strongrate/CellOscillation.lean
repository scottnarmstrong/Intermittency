module

public import Homogenization.Multiscale.NormalizedNorms
public import Homogenization.Ambient.Euclidean
public import Homogenization.CoarseGraining.Definitions
import Homogenization.Geometry.ConvexDomain
public import Homogenization.Geometry.TriadicPartition
import Homogenization.Geometry.CubeMetric
import Homogenization.Besov.Poincare.Projection
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Squared half-Hölder oscillations on open triadic descendants -/

public section

namespace SpontaneousStochasticity.Strongrate

open Homogenization MeasureTheory Filter
open scoped ENNReal BigOperators

/-- Integrating over the open descendants recovers the open-parent integral.
The partition on the half-open carriers supplies the identity up to null faces. -/
theorem strongrate_integral_cells {d : ℕ} (Q : Homogenization.TriadicCube d) (m : ℕ)
    (u : Vec d → ℝ) (hu : IntegrableOn u (openCubeSet Q)) :
    (∫ x in openCubeSet Q, u x) =
      ∑ R ∈ descendantsAtDepth Q m, ∫ x in openCubeSet R, u x := by
  rw [← setIntegral_cubeSet_eq_setIntegral_openCubeSet,
    cubeSet_eq_iUnion_descendantsAtDepth Q m]
  simp only [Finset.mem_coe]
  rw [integral_biUnion_finset (descendantsAtDepth Q m) (fun R _ => measurableSet_cubeSet R)
    (pairwiseDisjoint_descendantsAtDepth Q m)]
  · exact Finset.sum_congr rfl fun _ _ => setIntegral_cubeSet_eq_setIntegral_openCubeSet
  · intro R hR
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet R]
    exact hu.mono_set (openCubeSet_subset_of_mem_descendantsAtDepth hR)

private theorem strongrate_cell_diameter {d : ℕ} (R : Homogenization.TriadicCube d)
    {x y : Vec d} (hx : x ∈ cubeSet R) (hy : y ∈ cubeSet R) :
    euclideanDist x y ≤ Real.sqrt (d : ℝ) * cubeScaleFactor R := by
  have hr : 0 ≤ cubeScaleFactor R := (zpow_pos (by norm_num : (0 : ℝ) < 3) R.scale).le
  have hxy : dist x y ≤ cubeScaleFactor R := by
    have h := dist_triangle_right x y (cubeCenter R)
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    exact h.trans (by
      linarith only [Metric.mem_closedBall.mp (cubeSet_subset_closedBall R hx),
        Metric.mem_closedBall.mp (cubeSet_subset_closedBall R hy)])
  rw [euclideanDist, ← sq_le_sq₀ (euclideanNorm_nonneg _) (by positivity),
    euclideanNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), vecNormSq, vecDot]
  calc
    _ ≤ ∑ _ : Fin d, cubeScaleFactor R ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (dist_pi_le_iff hr).mp hxy i
      rw [Real.dist_eq] at hi
      have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
      rw [sq_abs] at hh
      simpa only [pow_two, Pi.sub_apply] using hh
    _ = _ := by simp

/-- A point in a cell differs from its cell average by at most the
half-Hölder constant times the square root of the Euclidean diameter. -/
private theorem strongrate_cell_sub_mean {d : ℕ} {R : Homogenization.TriadicCube d}
    {u : Vec d → ℝ} (hu : IntegrableOn u (openCubeSet R))
    {K : ℝ} (hK : 0 ≤ K)
    (hh : ∀ x ∈ openCubeSet R, ∀ y ∈ openCubeSet R,
      |u x - u y| ≤ K * euclideanDist x y ^ (1 / 2 : ℝ))
    {x : Vec d} (hx : x ∈ openCubeSet R) :
    |u x - volumeAverage (openCubeSet R) u| ≤
      K * (Real.sqrt (d : ℝ) * cubeScaleFactor R) ^ (1 / 2 : ℝ) := by
  let μ := normalizedCubeMeasure R
  have hμ : μ = ENNReal.ofReal ((cubeVolume R)⁻¹) •
      volume.restrict (openCubeSet R) := by
    change normalizedCubeMeasure R = _
    rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hμone : μ.real Set.univ = 1 := by
    rw [Measure.real, normalizedCubeMeasure_apply_univ, ENNReal.toReal_one]
  have huμ : Integrable u μ := by
    rw [hμ]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  have havg : volumeAverage (openCubeSet R) u = ∫ y, u y ∂μ := by
    rw [show μ = normalizedCubeMeasure R from rfl, ← cubeAverage_eq_integral_normalizedCubeMeasure]
    unfold volumeAverage cubeAverage
    rw [volume_openCubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet]
  have hconst : (∫ _ : Vec d, u x ∂μ) = u x := by rw [integral_const, hμone, one_smul]
  rw [havg, ← hconst, ← integral_sub (integrable_const _) huμ, ← Real.norm_eq_abs]
  have hpoint : ∀ᵐ y ∂μ, ‖u x - u y‖ ≤
      K * (Real.sqrt (d : ℝ) * cubeScaleFactor R) ^ (1 / 2 : ℝ) := by
    rw [hμ]
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet R)] with y hy
    rw [Real.norm_eq_abs]
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (euclideanDist_nonneg _ _) (strongrate_cell_diameter R
        (openCubeSet_subset_cubeSet R hx) (openCubeSet_subset_cubeSet R hy)) (by norm_num)) hK)
  simpa only [hμone, mul_one] using norm_integral_le_of_norm_le_const hpoint

/-- The sum of within-cell squared oscillations has the constant in
sections/07-exits.tex:309. At parent level one, depth `m = 1 - n`
gives the cell side `3^n`. -/
theorem strongrate_cell_oscillation {d : ℕ} (Q : Homogenization.TriadicCube d) (m : ℕ)
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (openCubeSet Q)))
    {K : ℝ} (hK : 0 ≤ K) (hh : ∀ x ∈ openCubeSet Q, ∀ y ∈ openCubeSet Q,
      |u x - u y| ≤ K * euclideanDist x y ^ (1 / 2 : ℝ)) :
    (∑ R ∈ descendantsAtDepth Q m,
      ∫ x in openCubeSet R, (u x - volumeAverage (openCubeSet R) u) ^ 2) ≤
      Real.sqrt (d : ℝ) * (cubeScaleFactor Q / (3 : ℝ) ^ m) * cubeVolume Q * K ^ 2 := by
  let S := descendantsAtDepth Q m
  let D := Real.sqrt (d : ℝ) * (cubeScaleFactor Q / (3 : ℝ) ^ m)
  have hD : 0 ≤ D := by
    dsimp [D, cubeScaleFactor]
    positivity
  have hTc (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      (∫ x in openCubeSet R, (u x - volumeAverage (openCubeSet R) u) ^ 2) ≤
        ∫ _x in openCubeSet R, (D * K ^ 2) := by
    let V := openCubeSet R
    let : IsFiniteMeasure (volume.restrict V) :=
      (isOpenBoundedConvexDomain_openCubeSet R).isFiniteMeasure_restrict_volume
    have hRQ := openCubeSet_subset_of_mem_descendantsAtDepth hR
    have hL := hu.mono_measure (Measure.restrict_mono_set volume hRQ)
    have hdev : MemLp (fun x => u x - volumeAverage V u) 2 (volume.restrict V) :=
      hL.sub (memLp_const _)
    apply setIntegral_mono_ae_restrict hdev.integrable_sq (integrable_const _)
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet R)] with x hx
    have h := strongrate_cell_sub_mean (hL.integrable one_le_two) hK
      (fun x hx y hy => hh x (hRQ hx) y (hRQ hy)) hx
    rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR] at h
    change |u x - volumeAverage V u| ≤ K * D ^ (1 / 2 : ℝ) at h
    convert pow_le_pow_left₀ (abs_nonneg _) h 2 using 1
    · exact (sq_abs _).symm
    · rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hD, mul_comm]
  have hsum := Finset.sum_le_sum hTc
  rw [← strongrate_integral_cells Q m _ (integrableOn_const (volume_openCubeSet_lt_top Q).ne)] at hsum
  simpa only [setIntegral_const, Measure.real, volume_openCubeSet_toReal, smul_eq_mul, D,
    mul_assoc, mul_comm, mul_left_comm] using hsum

end SpontaneousStochasticity.Strongrate
