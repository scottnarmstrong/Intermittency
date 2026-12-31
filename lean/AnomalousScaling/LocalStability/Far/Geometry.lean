module

public import AnomalousScaling.LocalStability.Defs.Region
import AnomalousScaling.LocalStability.Pairings.Geometry
import AnomalousScaling.LocalStability.Whitney.Packing
import AnomalousScaling.Block.Defect12.Indicator

/-!
# Geometry of the far chain

The top chain cube is inside (W). The patch and all Whitney dilations by
81 fit inside the two-scale shrink of the bottom chain cube
(AZ `sections/12-local-stability.tex:303–305`).
-/

public section

open Homogenization Metric
open AnomalousScaling.LocalStability.Whitney

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- The top chain cube is contained in the child. -/
theorem loc_far_top_subset_child {z z' : Vec d} {L : ℤ} (hz : z' ∈ cube z (L - 2)) :
    cube z' (L - 1) ⊆ cube z L := by
  rw [Block.blk_cube_eq_ball] at hz
  rw [Block.blk_cube_eq_ball, Block.blk_cube_eq_ball]
  intro x hx
  have h₁ := dist_triangle x z' z
  have h₂ := mem_ball.1 hx
  have h₃ := mem_ball.1 hz
  rw [zpow_sub₀ three_ne_zero] at h₂ h₃
  norm_num at h₂ h₃
  exact mem_ball.2 (by linarith only [h₁, h₂, h₃, zpow_pos (three_pos : (0 : ℝ) < 3) L])

/-- The patch and the (81Q) lie in (U_{L^\sharp-2}). -/
theorem loc_far_patch_subset_bottom [NeZero d] (z' : Vec d) (L' : ℤ) :
    patch (cube z' L') L' ⊆ cube z' (farScale d L' - 2) ∧
      ∀ Q ∈ whitneyCubes (cube z' L') L',
        cube (cubeCenter Q) (Q.scale + 4) ⊆ cube z' (farScale d L' - 2) := by
  have hcube : cube z' L' = translateSet z' (openCubeSet (originCube d L')) := by
    ext y
    rw [mem_translateSet_iff_sub_mem, cube, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, neg_add_eq_sub]
  have hsd : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have ht : Real.sqrt (d : ℝ) ≤ (3 : ℝ) ^ ⌈Real.logb 3 (Real.sqrt d)⌉ := by
    rw [← Real.rpow_intCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).1 (Int.le_ceil _)
  have hR : 81 * Real.sqrt (d : ℝ) * (3 : ℝ) ^ L' ≤ (3 : ℝ) ^ (farScale d L' - 2) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
      (by positivity)).trans_eq ?_
    rw [show (81 : ℝ) = 3 ^ (4 : ℤ) by norm_num, ← zpow_add₀ three_ne_zero,
      ← zpow_add₀ three_ne_zero]
    congr 1
    unfold farScale farOffset
    omega
  have hRp : (0 : ℝ) < (3 : ℝ) ^ L' := zpow_pos three_pos _
  have hcontain : ball z' ((1 / 2 + 6 * Real.sqrt d) * (3 : ℝ) ^ L') ⊆
      cube z' (farScale d L' - 2) := by
    rw [Block.blk_cube_eq_ball]
    refine ball_subset_ball ?_
    have h := mul_le_mul_of_nonneg_right hsd hRp.le
    nlinarith only [h, hR, hRp]
  refine ⟨?_, ?_⟩
  · rw [hcube]
    exact (patch_subset_grandchild_ball z' L').trans hcontain
  · intro Q hQ
    have hcQ : cubeCenter Q ∈ patch (cube z' L') L' := by
      refine (whitney_partition_b hQ).2.2.2.2 ?_
      rw [pairings_dilatedCube_eq_ball]
      exact mem_ball_self (by positivity)
    have hcz := mem_ball.1 (patch_subset_grandchild_ball z' L' (hcube ▸ hcQ))
    have hscale : (3 : ℝ) ^ (Q.scale + 4) ≤ 27 * (3 : ℝ) ^ L' := by
      have hq : Q.scale + 4 ≤ L' + 3 := by
        have := whitney_scale_le hQ
        omega
      refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hq).trans_eq ?_
      rw [zpow_add₀ three_ne_zero, mul_comm]
      norm_num
    rw [Block.blk_cube_eq_ball, Block.blk_cube_eq_ball]
    intro x hx
    have hxQ := mem_ball.1 hx
    have h := dist_triangle x (cubeCenter Q) z'
    have hsd' := mul_le_mul_of_nonneg_right hsd hRp.le
    exact mem_ball.2 (by nlinarith only [h, hxQ, hcz, hscale, hR, hsd', hRp])

end AnomalousScaling.LocalStability
