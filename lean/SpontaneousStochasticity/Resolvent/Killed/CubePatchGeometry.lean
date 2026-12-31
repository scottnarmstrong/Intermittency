module

public import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionBox
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Patch radii depending only on the stream seminorm

At each point choose a radius with face clearance and small Hölder contrast.
Working on the cube at the origin lets these same radii serve all translates.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing

variable {d : ℕ}

/-- A coordinate cube closure is convex. -/
theorem killed_convex_closedCube (z : Vec d) (L : ℝ) :
    Convex ℝ {x | MemAxisCubeClosure z L x} := by
  have heq : {x | MemAxisCubeClosure z L x} =
      Set.pi Set.univ (fun i => Set.Icc (z i) (z i + L)) := by
    ext x
    simp only [MemAxisCubeClosure, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, forall_const]
  rw [heq]
  exact convex_pi fun i _ => convex_Icc (z i) (z i + L)

/-- Membership of the translated closed cube. -/
theorem killed_mem_closedCube_add (z y : Vec d) (L : ℝ) :
    MemAxisCubeClosure z L (z + y) ↔ MemAxisCubeClosure 0 L y := by
  constructor <;> intro hy i <;> specialize hy i <;>
    simp only [Pi.add_apply, Pi.zero_apply, zero_add] at * <;>
    constructor <;> linarith only [hy.1, hy.2]

/-- Face clearance is unchanged by translation. -/
theorem killed_faceClearance_add {z y : Vec d} {L R : ℝ}
    (h : AxisCubeFaceClearance 0 L R y) : AxisCubeFaceClearance z L R (z + y) := by
  constructor
  · intro i hi
    have hne : y i ≠ (0 : Vec d) i := by
      intro he
      simp only [Pi.zero_apply] at he
      exact hi (by simp [Pi.add_apply, he])
    have hle := h.1 i hne
    simp only [Pi.zero_apply, sub_zero, Pi.add_apply] at hle ⊢
    linarith only [hle]
  · intro i hi
    have hne : y i ≠ (0 : Vec d) i + L := by
      intro he
      exact hi (by simpa only [Pi.add_apply, Pi.zero_apply, zero_add] using congrArg (z i + ·) he)
    have hle := h.2 i hne
    simp only [Pi.zero_apply, zero_add, Pi.add_apply] at hle ⊢
    linarith only [hle]

/-- A ball and its center translate together. -/
theorem killed_mem_euclideanBall_add (z x y : Vec d) (R : ℝ) :
    z + y ∈ euclideanBall (z + x) R ↔ y ∈ euclideanBall x R := by
  change vecNormSq (z + y - (z + x)) < R ^ 2 ↔ vecNormSq (y - x) < R ^ 2
  rw [show z + y - (z + x) = y - x by abel]

/-- An upper bound for the coefficient seminorm specifies a small-contrast
radius, simultaneously with the geometric face clearance at a patch center. -/
theorem killed_exists_holder_patch_radius [NeZero d]
    (z : Vec d) {L θ K m δ : ℝ} (hL : 0 < L) (hθ : 0 < θ) (hK : 0 ≤ K)
    (hm : 0 < m) (hδ : 0 < δ) {x : Vec d} (hx : MemAxisCubeClosure z L x) :
    ∃ R > 0, AxisCubeFaceClearance z L R x ∧ K * R ^ θ ≤ m * δ := by
  have hconst : ContinuousOn
      (fun _ : Vec d => (1 : Mat d) - (1 : ℝ) • (1 : Mat d))
      {y | MemAxisCubeClosure z L y} := continuousOn_const
  obtain ⟨r, hr, hc, -⟩ := exists_boundary_freezing_radius z hL
    (by norm_num : (0 : ℝ) < 1) hconst hx hδ
  let a := m * δ / (K + 1)
  have ha : 0 < a := div_pos (mul_pos hm hδ) (by linarith only [hK])
  let s := a ^ θ⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos ha _
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  have hRp : R ^ θ ≤ a := by
    have hp := Real.rpow_le_rpow hR.le (min_le_right r s) hθ.le
    rwa [show s ^ θ = a from Real.rpow_inv_rpow ha.le hθ.ne'] at hp
  refine ⟨R, hR, ⟨fun i hi => (min_le_left r s).trans (hc.1 i hi),
    fun i hi => (min_le_left r s).trans (hc.2 i hi)⟩, ?_⟩
  calc
    K * R ^ θ ≤ K * a := mul_le_mul_of_nonneg_left hRp hK
    _ ≤ (K + 1) * a := mul_le_mul_of_nonneg_right (by linarith) ha.le
    _ = m * δ := by
      dsimp [a]
      field_simp [show K + 1 ≠ 0 by linarith only [hK]]

end SpontaneousStochasticity.Resolvent
