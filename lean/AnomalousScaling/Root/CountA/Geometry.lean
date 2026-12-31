module

public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Root.Near.Radius
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Mathlib.Tactic.Linarith

/-!
# Geometry of paths relative to a child window

The distance estimate in `sections/07-root.tex:363,397` keeps the
lower-scale path cubes far from the child whenever the path starts
outside its count region.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3

namespace AnomalousScaling.Root

/-- The path cube at or below the child's scale misses the near region of the
child when its physical base point is outside the child's count region. -/
theorem Window.countA_pathCube_disjoint_nbhd {d : ℕ} (V : Window d) (T : Finset ℤ)
    {i : ℤ} (hi : i ≤ V.scale) {z : Vec d}
    (hz : matVecMul (V.rot : Mat d) z ∉ V.nbhd (rhoC d)) :
    Disjoint (closure (rotCube (V.rot : Mat d) (pathCentre T i z) i))
      (closure (V.nbhd (rho2 d))) := by
  suffices h : Disjoint (rotCube (V.rot : Mat d) (pathCentre T i z) i)
      (V.nbhd (rho2 d + 1)) from
    (h.closure_left (rootNear_isOpen_nbhd V _)).mono_right
      (V.closure_nbhd_subset (lt_add_one _))
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨w, hw, hdist⟩
  let R : Mat d := V.rot
  have hpz := AnomalousScaling.norm_sub_lt_of_mem_pathCube hp
  have hscale : (3 : ℝ) ^ (i + 1) = 3 * (3 : ℝ) ^ i := by
    rw [zpow_add_one₀ three_ne_zero, mul_comm]
  have hmem : z - p ∈ openCubeSet (originCube d (i + 1)) := by
    have hball : z ∈ cube p (i + 1) := by
      rw [AnomalousScaling.mem_cube_iff_norm_sub_lt, norm_sub_rev, hscale]
      linarith only [hpz, zpow_pos (three_pos : (0 : ℝ) < 3) i]
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hball
    exact hball
  have hbound := Provider.Stream.vecNorm_le_of_mem_openCubeSet_originCube hmem
  have hrad : vecNorm (matVecMul R z - matVecMul R p) ≤
      Real.sqrt d * (3 * (3 : ℝ) ^ V.scale / 2) := by
    rw [show matVecMul R z - matVecMul R p = matVecMul R (z - p) from
      (Matrix.mulVec_sub R z p).symm, vecNorm_matVecMul_orthogonal V.rot.2]
    rw [hscale] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num) hi) zero_le_three) two_pos.le)
      (Real.sqrt_nonneg _))
  apply hz
  refine ⟨w, hw, (AnomalousScaling.Root.rootVecNorm_sub_le _ (matVecMul R p) _).trans_lt ?_⟩
  have hzpow : 0 ≤ Real.sqrt d * (3 : ℝ) ^ V.scale := by positivity
  change vecNorm (matVecMul R p - w) < (rho2 d + 1) * Real.sqrt d * (3 : ℝ) ^ V.scale at hdist
  unfold rhoC
  nlinarith only [hrad, hdist, hzpow]

end AnomalousScaling.Root
