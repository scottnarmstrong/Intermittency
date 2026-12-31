module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Interior margins and dilations of the covariance cubes -/

public section

open Homogenization Book.Ch02 Filter Set
open scoped Pointwise

namespace AZCondensed.Fresh.Covariance

variable {d : ℕ}

/-- An infinity-norm displacement of at most one quarter of the side length
places a point at the stated Euclidean distance from the cube boundary. -/
theorem mem_cube_and_margin_of_norm_le (z x : Vec d) (m : ℤ)
    (hx : ‖x - z‖ ≤ (3 : ℝ) ^ m / 4) :
    x ∈ cube z m ∧ ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a) := by
  have hp := zpow_pos (show (0 : ℝ) < 3 by norm_num) m
  have hcoord (i : Fin d) : |x i - z i| ≤ (3 : ℝ) ^ m / 4 :=
    (norm_le_pi_norm (x - z) i).trans hx
  refine ⟨Prelim.mem_cube_iff_coord.2 (fun i ↦ (hcoord i).trans_lt (by linarith)), ?_⟩
  intro a ha
  by_contra! h
  have hmem : a ∈ cube z m := Prelim.mem_cube_iff_coord.2 fun i ↦ by
    have hi : |x i - a i| ≤ vecNorm (x - a) :=
      PiLp.norm_apply_le (WithLp.toLp 2 (x - a) : EuclideanSpace ℝ (Fin d)) i
    calc
      |a i - z i| = |(a i - x i) + (x i - z i)| := by congr 1; ring
      _ ≤ |a i - x i| + |x i - z i| := abs_add_le _ _
      _ < _ := by rw [abs_sub_comm (a i)]; linarith only [hi, h, hcoord i]
  exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.2 (Model.cube_isDomain z m).1) ha hmem

/-- Every bounded set eventually lies inside the central quarter-radius of
the expanding centred triadic cubes. -/
theorem eventually_norm_le_cube_quarter_radius {K : Set (Vec d)}
    (hK : Bornology.IsBounded K) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ‖x‖ ≤ (3 : ℝ) ^ (n : ℤ) / 4 := by
  obtain ⟨C, hC⟩ := hK.exists_norm_le
  have hg := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  filter_upwards [hg.eventually_ge_atTop (4 * C)] with n hn x hx
  rw [zpow_natCast]
  linarith only [hn, hC x hx]

/-- The centred triadic cube rescales by subtracting the dilation scale. -/
theorem zpow_smul_cube_zero (m k : ℤ) :
    (3 : ℝ) ^ (-k) • cube (0 : Vec d) m = cube (0 : Vec d) (m - k) := by
  let r := (3 : ℝ) ^ (-k)
  have hr : 0 < r := by dsimp [r]; positivity
  have he : (3 : ℝ) ^ (m - k) = r * (3 : ℝ) ^ m := by
    rw [show m - k = -k + m by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Prelim.mem_cube_iff_coord,
    Prelim.mem_cube_iff_coord, he]
  simp only [Pi.smul_apply, Pi.zero_apply, sub_zero, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_left_comm r (1 / 2)]

/-- The quarter-side Euclidean boundary condition scales with the centred
cube under the covariance normalization. -/
theorem zpow_smul_cube_margin (m k : ℤ) (x : Vec d)
    (hx : ∀ a ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a)) :
    ∀ b ∈ frontier (cube (0 : Vec d) (m - k)),
      (3 : ℝ) ^ (m - k) / 4 ≤ vecNorm ((3 : ℝ) ^ (-k) • x - b) := by
  let r := (3 : ℝ) ^ (-k)
  have hr : 0 < r := by dsimp [r]; positivity
  have he : (3 : ℝ) ^ (m - k) = r * (3 : ℝ) ^ m := by
    rw [show m - k = -k + m by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  have hs : r • frontier (cube (0 : Vec d) m) = frontier (cube (0 : Vec d) (m - k)) := by
    let e : Vec d ≃ₜ Vec d := Homeomorph.smulOfNeZero r hr.ne'
    change e '' frontier (cube (0 : Vec d) m) = _
    rw [e.image_frontier]
    exact congrArg frontier (zpow_smul_cube_zero m k)
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.1 (hs ▸ hb)
  rw [he, ← smul_sub]
  change r * (3 : ℝ) ^ m / 4 ≤ ‖(WithLp.toLp 2 (r • (x - a)) : EuclideanSpace ℝ (Fin d))‖
  rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hr.le, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hx a ha) hr.le

end AZCondensed.Fresh.Covariance
