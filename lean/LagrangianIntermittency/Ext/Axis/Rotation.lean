module

public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import LagrangianIntermittency.Frozen.lagStructureFn_rotation
import AnomalousScaling.FirstOrder.Mean.Symmetry

/-! # Signed permutations of the path moments

A signed permutation preserves the start and stopping cubes. The rotated-cube identities
therefore give invariance of the ordinary path moments under the signed permutation.
-/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem axis_rot_eq (M : ABKModel d) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ)
    (hU : rotCube R 0 m = cube 0 m) (ξ : Vec d) (ω : ℤ → ShellField d) :
    rotContinuousSolution M hR m ξ ω = continuousSolution M m ξ ω := by
  classical
  have := neZero_of_model M
  let rep (U : Set (Vec d)) (h : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) :=
    if hrep : ∃! u, IsContinuousRep U h (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω h.2.1) ξ u
    then Classical.choose hrep else fun x ↦ vecDot ξ x
  have hrep (U V : Set (Vec d)) (hUV : U = V)
      (h : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
      (h' : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) : rep U h = rep V h' := by
    subst V
    rfl
  exact hrep _ _ hU _ _

/-- The annealed structure and dissipation functions are invariant under signed permutations. -/
theorem axis_lagMoments_signedPermutation (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {m n : ℤ} (hmn : n + 2 ≤ m) {p : ℝ} (hp : 1 ≤ p)
    {R : Mat d} (hR : IsSignedPermutationMatrix R) (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) :
    lagStructureFn M hd hγ p m n (matVecMul R.transpose ξ) = lagStructureFn M hd hγ p m n ξ ∧
    lagDissipationFn M hd hγ p m n (matVecMul R.transpose ξ) = lagDissipationFn M hd hγ p m n ξ := by
  have : NeZero d := ⟨by omega⟩
  have hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2 hR.mul_transpose_self
  obtain ⟨_, _, hpres, _⟩ := FirstOrder.mean_signedPermutation_geometry hR
  have hU (k : ℤ) : rotCube R 0 k = cube 0 k := by
    rw [FirstOrder.mean_rotCube_eq_cube hRo hpres, matVecMul_zero]
  have h := (lagStructureFn_rotation d hd cstar hcstar γ hγ M hM hRot m n hmn p hp ξ hξ).1
    ⟨R, hRo⟩
  dsimp only at h
  constructor
  · rw [← h.1]
    unfold lagStructureFn quenchedLagStructureFn
    simp only [axis_rot_eq M hRo m (hU m), hU]
  · rw [← h.2.2]
    unfold lagDissipationFn quenchedLagDissipationFn
    simp only [hU]
    refine lintegral_congr fun ω ↦ ?_
    have hgrad (U V : Set (Vec d)) (hUV : U = V)
        (h : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (h' : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) :
        solutionGrad U h (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω h.2.1) ξ 0 =
        solutionGrad V h' (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω h'.2.1) ξ 0 := by
      subst V
      rfl
    rw [hgrad _ _ (hU m) _ (cube_isDomain 0 m)]

end LagrangianIntermittency
