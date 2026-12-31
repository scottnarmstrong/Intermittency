module

public import AnomalousScaling.Fresh.Inner.Moments
public import Homogenization.Probability.Scalarization
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Frozen.eq_innerMatrix_iff
import AnomalousScaling.Prelim.Pullback.Environment
import Homogenization.Probability.OriginCubeSymmetry
import Homogenization.Probability.RandomField
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Signed-permutation invariance of the mean inner matrix

The sign flips and coordinate swaps in AZ Assumption 1.1(iv) preserve both
concentric cubes in the definition of the inner matrix.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise Pointwise

namespace AnomalousScaling.Fresh

variable {d : ℕ} [NeZero d]

private theorem innerMatrix_conj {ν : ℝ} (hν : 0 < ν) (l : ℤ)
    (ω : ℤ → ShellField d) {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hpres : ∀ k : ℤ, ∀ x : Vec d, matVecMul R x ∈ cube 0 k ↔ x ∈ cube 0 k) :
    innerMatrix hν l 0 (envPull R 0 ω) = R.transpose * innerMatrix hν l 0 ω * R := by
  have hpre (k : ℤ) : cube (0 : Vec d) k = (fun x ↦ matVecMul R (x + 0)) ⁻¹' cube 0 k := by
    ext x
    simp only [Set.mem_preimage, add_zero, hpres]
  have himg (k : ℤ) : (fun x ↦ matVecMul R (x + 0)) '' cube 0 k = cube 0 k := by
    have hsurj : Function.Surjective (fun x : Vec d ↦ matVecMul R (x + 0)) := fun x ↦
      ⟨matVecMul (matTranspose R) x, by simp only [add_zero, matVecMul_matVecMul_transpose hR]⟩
    calc
      _ = (fun x ↦ matVecMul R (x + 0)) '' ((fun x ↦ matVecMul R (x + 0)) ⁻¹' cube 0 k) :=
        congrArg _ (hpre k)
      _ = _ := Set.image_preimage_eq _ hsurj
  have hC := cube_isDomain (0 : Vec d) l
  have hconv := isOpenBoundedConvexDomain_cube_zero (d := d) l
  have ha := coeffField_isUniformlyElliptic hν l ω hC.2.1
  have heq := rigidPull_coeffField hR 0 ν l ω
  have ha' := coeffField_isUniformlyElliptic hν l (envPull R 0 ω) hC.2.1
  have hS := cube_sub_two_subset (0 : Vec d) l
  apply Matrix.mulVec_injective
  funext ξ
  have h := volumeAverageVec_solutionGrad_rigidPull hR 0 hconv hconv (hpre l) hC hC ha
    (by rw [heq]; exact ha') (matVecMul R ξ) hS
  have hG (b : CoeffField d) (hb : IsUniformlyElliptic (cube (0 : Vec d) l) b)
      (he : b = coeffField ν l (envPull R 0 ω)) :
      solutionGrad _ hC b hb ξ 0 =
        solutionGrad _ hC (coeffField ν l (envPull R 0 ω)) ha' ξ 0 := by
    subst b
    rfl
  rw [himg (l - 2), matVecMul_transpose_matVecMul hR, hG _ _ heq] at h
  have hQ (η : ℤ → ShellField d) (v : Vec d) :
      matVecMul (innerMatrix hν l 0 η) v =
        cubeAverage hν l 0 η (cube 0 (l - 2)) v :=
    (eq_innerMatrix_iff hν l 0 η _).1 rfl v
  change matVecMul (innerMatrix hν l 0 (envPull R 0 ω)) ξ =
    matVecMul (R.transpose * innerMatrix hν l 0 ω * R) ξ
  rw [show matVecMul (R.transpose * innerMatrix hν l 0 ω * R) ξ =
    matVecMul (matTranspose R) (matVecMul (innerMatrix hν l 0 ω) (matVecMul R ξ)) by
      change (R.transpose * innerMatrix hν l 0 ω * R).mulVec ξ =
        R.transpose.mulVec ((innerMatrix hν l 0 ω).mulVec (R.mulVec ξ))
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]]
  rw [hQ, hQ, cubeAverage, cubeAverage, h, matVecMul_transpose_matVecMul hR]

private theorem inner_integral_conj (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) (l : ℤ)
    {R : Mat d} (hR : IsSignedPermutationMatrix R)
    (hpres : ∀ k : ℤ, ∀ x : Vec d, matVecMul R x ∈ cube 0 k ↔ x ∈ cube 0 k) :
    R.transpose * (∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure) * R =
      ∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure := by
  have hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    exact hR.mul_transpose_self
  have hrotate : envPull R 0 = ShellField.rotateSequence R hR := by
    funext ω k
    apply ShellField.ext
    intro x
    rw [envPull, shellPull_apply, ShellField.rotateSequence_apply, ShellField.rotate_apply,
      rigidPull, add_zero]
  have hmap : M.P.toMeasure.map (envPull R 0) = M.P.toMeasure := by
    rw [hrotate]
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure (M.J3.hyperoctahedral R hR)
  let L : Mat d →L[ℝ] Mat d :=
    ((LinearMap.mulRight ℝ R).comp (LinearMap.mulLeft ℝ R.transpose)).toContinuousLinearMap
  have hQ := integrable_innerMatrix M hν l (0 : Vec d)
  have hL : (∫ ω, R.transpose * innerMatrix hν l 0 ω * R ∂M.P.toMeasure) =
      R.transpose * (∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure) * R :=
    L.integral_comp_comm hQ
  rw [← hL]
  simp_rw [← innerMatrix_conj hν l _ hRo hpres]
  have hs : AEStronglyMeasurable (innerMatrix hν l 0) (M.P.toMeasure.map (envPull R 0)) :=
    by rw [hmap]; exact hQ.aestronglyMeasurable
  simpa only [hmap] using (integral_map (measurable_envPull R 0).aemeasurable hs).symm

theorem isScalarMatrix_integral_innerMatrix (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) (l : ℤ) :
    IsScalarMatrix (∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure) := by
  have hzero (k : ℤ) : cube (0 : Vec d) k = openCubeSet (originCube d k) := by
    rw [cube, zero_vadd]
  apply isScalarMatrix_of_isSignFlipInvariant_of_isSwapInvariant
  · intro i
    have h := inner_integral_conj M hν l (isSignedPermutationMatrix_signFlipMatrix i)
      (fun k x ↦ by
        rw [hzero]
        exact mem_openCubeSet_originCube_signFlipMatrix_iff i)
    simpa only [signFlipMatrix, Matrix.diagonal_transpose] using h
  · intro i j
    have h := inner_integral_conj M hν l (isSignedPermutationMatrix_swap i j)
      (fun k x ↦ by
        rw [hzero]
        exact mem_openCubeSet_originCube_swap_iff i j)
    simpa only [Matrix.transpose_swap] using h

end AnomalousScaling.Fresh
