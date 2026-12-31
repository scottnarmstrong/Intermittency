module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.rotCubeMatrix
public import AnomalousScaling.Prelim.Pullback.Environment
import IntermittentField.Frozen.eq_cubeMatrix_iff
import IntermittentField.Frozen.eq_rotCubeMatrix_iff
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.SecondOrder.Slopes.Translate

/-! # Pathwise covariance of cube matrices under rigid motions -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

variable {d : ℕ} [NeZero d]

private theorem solutionGrad_congr_domain_coeff
    {U V : Set (Vec d)} (hUV : U = V) {a b : CoeffField d} (hab : a = b)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
    (ha : IsUniformlyElliptic U a) (hb : IsUniformlyElliptic V b) (ξ : Vec d) :
    solutionGrad U hU a ha ξ 0 = solutionGrad V hV b hb ξ 0 := by
  subst V
  subst b
  rfl

private theorem rotCube_average_pullback {ν : ℝ} (hν : 0 < ν)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y w : Vec d) (s n : ℤ) (hw : cube w n ⊆ cube (0 : Vec d) s)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    volumeAverageVec (rotCube R (y + w) n)
      (solutionGrad (rotCube R y s) (rotCube_isDomain hR y s) (coeffField ν s ω)
        (coeffField_isUniformlyElliptic hν s ω (rotCube_isDomain hR y s).2.1) ξ 0) =
      matVecMul R (AnomalousScaling.cubeAverage hν s 0 (envPull R y ω) (cube w n)
        (matVecMul (matTranspose R) ξ)) := by
  let T : Vec d → Vec d := fun x ↦ matVecMul R (x + y)
  have hT : Function.Surjective T := by
    intro x
    refine ⟨matVecMul (matTranspose R) x - y, ?_⟩
    change matVecMul R (matVecMul (matTranspose R) x - y + y) = x
    rw [sub_add_cancel, matVecMul_matVecMul_transpose hR]
  have hpre : T ⁻¹' rotCube R (y + w) n = cube w n := preimage_rigid_rotCube hR y w n
  have himage : T '' cube w n = rotCube R (y + w) n := by
    rw [← hpre, hT.image_preimage]
  have hcoeff := rigidPull_coeffField hR y ν s ω
  have hU := rotCube_isDomain hR y s
  have hV := cube_isDomain (0 : Vec d) s
  have ha := coeffField_isUniformlyElliptic hν s ω hU.2.1
  have hb := coeffField_isUniformlyElliptic hν s (envPull R y ω) hV.2.1
  have hpull : IsUniformlyElliptic (cube (0 : Vec d) s) (rigidPull R y (coeffField ν s ω)) :=
    hcoeff ▸ hb
  rw [← himage, volumeAverageVec_solutionGrad_rigidPull hR y
    (isOpenBoundedConvexDomain_rotCube hR y s) (isOpenBoundedConvexDomain_cube_zero s)
    (cube_zero_eq_preimage_rotCube hR y s) hU hV ha hpull ξ hw, AnomalousScaling.cubeAverage]
  rw [solutionGrad_congr_domain_coeff rfl hcoeff hV hV hpull hb]

/-- Pulling back the domain, averaging cube and environment conjugates the cube matrix. -/
theorem rotCubeMatrix_eq_cubeMatrix_envPull {ν : ℝ} (hν : 0 < ν)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (v : Vec d) (c : CubePair d) (ω : ℤ → ShellField d) :
    R.transpose * rotCubeMatrix hν hR v c ω * R =
      cubeMatrix hν c.1.1.2 c.1.1.1 (cube c.1.2.1 c.1.2.2) (envPull R v ω) := by
  let z := c.1.1.1
  let s := c.1.1.2
  let q := c.1.2.1
  let n := c.1.2.2
  let w := q - z
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hz : z + w = q := add_sub_cancel z q
  have hw : cube w n ⊆ cube (0 : Vec d) s := by
    rw [← preimage_rigid_rotCube h1 z w n, cube_zero_eq_preimage_rotCube h1 z s,
      hz, compare_rotCube_one, compare_rotCube_one]
    exact Set.preimage_mono c.2
  have henv : envPull 1 z (envPull R v ω) = envPull R (v + z) ω := by
    funext k
    refine ShellField.ext fun x ↦ ?_
    rw [SecondOrder.so_envPull_one_apply]
    change shellPull R v (ω k) (x + z) = shellPull R (v + z) (ω k) x
    rw [shellPull_apply, shellPull_apply, rigidPull, rigidPull, add_assoc, add_comm z v]
  apply (eq_cubeMatrix_iff hν s z (cube q n) (cube_isDomain q n) c.2 _ _).2
  intro ξ
  have hrot := (eq_rotCubeMatrix_iff hν hR v c ω _).1 rfl (matVecMul R ξ)
  have hleft := rotCube_average_pullback hν hR (v + z) w s n hw ω (matVecMul R ξ)
  rw [add_assoc v z w, hz, matVecMul_transpose_matVecMul hR] at hleft
  have hright := rotCube_average_pullback hν h1 z w s n hw (envPull R v ω) ξ
  rw [hz, compare_rotCube_one, henv] at hright
  simp only [show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one,
    show ∀ u : Vec d, matVecMul (1 : Mat d) u = u from Matrix.one_mulVec] at hright
  have hdomain := solutionGrad_congr_domain_coeff (compare_rotCube_one z s) rfl
    (rotCube_isDomain h1 z s) (cube_isDomain z s)
    (coeffField_isUniformlyElliptic hν s (envPull R v ω) (rotCube_isDomain h1 z s).2.1)
    (coeffField_isUniformlyElliptic hν s (envPull R v ω) (cube_isDomain z s).2.1) ξ
  rw [hdomain] at hright
  change (R.transpose * rotCubeMatrix hν hR v c ω * R).mulVec ξ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change matVecMul (matTranspose R) (matVecMul (rotCubeMatrix hν hR v c ω) (matVecMul R ξ)) = _
  rw [hrot, hleft, matVecMul_transpose_matVecMul hR]
  exact hright.symm

end IntermittentField
