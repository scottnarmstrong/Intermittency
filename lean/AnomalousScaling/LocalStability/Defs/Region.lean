module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.LocalStability.Whitney.Patch
import AnomalousScaling.LocalStability.Whitney.Packing
import Homogenization.Geometry.ConvexDomain

/-!
# The graded patch: shape and the far scales

AZ `sections/12-local-stability.tex:47` and `:301-305`. The radius is `δ`-Lipschitz (it equals
`3^{L'}` on `N'` and is at most `3^{L'}`: `AnomalousScaling.LocalStability.Whitney`). The patch of a convex set is convex and
lies within `6√d 3^{L'}` of it; the closure of the patch of the grandchild `W' = z' + □_{L'}`
lies in the child `W = z + □_L` when `z' ∈ I_z` and `L - L' ≥ a₁ + 3`. Here `a₁` is
`farOffset d` and `L^♯ = L' + a₁` is `farScale d L'`; the chain cubes `U_l` of the source are
`cube z' l`.
-/

public section

open Metric Homogenization
open AnomalousScaling.LocalStability.Whitney
open scoped Pointwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `a₁ = 6 + ⌈log₃ √d⌉`. -/
@[expose] noncomputable def farOffset (d : ℕ) : ℤ := 6 + ⌈Real.logb 3 (Real.sqrt d)⌉

/-- `L^♯ = L' + a₁`. -/
@[expose] noncomputable def farScale (d : ℕ) (L' : ℤ) : ℤ := L' + farOffset d

private theorem nine_fourths_lt [NeZero d] {n : ℤ} (hn : farOffset d + 3 ≤ n) :
    9 / 4 * (1 / 2 + 6 * Real.sqrt d) < (3 : ℝ) ^ n := by
  have hd : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast NeZero.one_le
  have h1 : Real.sqrt d ≤ (3 : ℝ) ^ ⌈Real.logb 3 (Real.sqrt d)⌉ := by
    rw [← Real.rpow_intCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).1 (Int.le_ceil _)
  have h2 : (3 : ℝ) ^ (9 : ℤ) * (3 : ℝ) ^ ⌈Real.logb 3 (Real.sqrt d)⌉ ≤ (3 : ℝ) ^ n := by
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by unfold farOffset at hn; omega)
  have h3 : (3 : ℝ) ^ (9 : ℤ) = 19683 := by norm_num
  rw [h3] at h2
  linarith

/-- The closure of the patch of the grandchild lies in the child. -/
theorem closure_patch_subset_cube [NeZero d] {z z' : Vec d} {L L' : ℤ}
    (hz : z' ∈ cube z (L - 2)) (hL : farOffset d + 3 ≤ L - L') :
    closure (patch (cube z' L') L') ⊆ cube z L := by
  have hcube : cube z' L' = translateSet z' (openCubeSet (originCube d L')) := by
    ext y
    rw [mem_translateSet_iff_sub_mem, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub]
  have hsub : closure (patch (cube z' L') L') ⊆
      closedBall z' ((1 / 2 + 6 * Real.sqrt d) * (3 : ℝ) ^ L') :=
    closure_minimal ((hcube ▸ patch_subset_grandchild_ball z' L').trans ball_subset_closedBall)
      isClosed_closedBall
  intro x hx
  have hx' := mem_closedBall.1 (hsub hx)
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hz ⊢
  intro i
  have h1 := abs_le.1 ((Real.dist_eq _ _ ▸ dist_le_pi_dist x z' i).trans hx')
  have h2 := hz i
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply] at h2 ⊢
  have h3 : (3 : ℝ) ^ (L - 2) * 9 = 3 ^ L := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), sub_add_cancel]
  have h4 : (3 : ℝ) ^ (L - L') * 3 ^ L' = 3 ^ L := by
    rw [← zpow_add₀ (by norm_num), sub_add_cancel]
  have h5 := mul_lt_mul_of_pos_right (nine_fourths_lt (d := d) hL)
    (zpow_pos (by norm_num : (0 : ℝ) < 3) L')
  rw [h4] at h5
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end AnomalousScaling.LocalStability
