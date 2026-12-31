module

public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Model.Law.Invariance
public import AZCondensed.Prelim.DirichletMap.Rotation
import Algsuperdiff.Section3.Cutoff.Control

/-!
# Rotation law of the Dirichlet solution

Adapted from `AnomalousScaling/Prelim/Pullback/Environment.lean` and
`AnomalousScaling/Prelim/Pullback/Field.lean`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Increments

variable {d : ℕ}

private theorem summable_entry {ω : ℤ → ShellField d} (h : Cutoff.LowerTailGood ω)
    (m : ℤ) (x : Vec d) (i j : Fin d) : Summable fun r : ℕ ↦ ω (m - r) x i j := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖x‖) (show (1 : ℝ) < 3 by norm_num)
  have hx : x ∈ openCubeSet (originCube d n) := mem_openCubeSet_originCube_iff.2 fun a ↦ by
    have h1 := norm_le_pi_norm x a
    rw [Real.norm_eq_abs] at h1
    have h2 : |x a| < (1 / 2 : ℝ) * (3 : ℝ) ^ (n : ℤ) := by
      rw [zpow_natCast]
      linarith only [h1, hn]
    rw [neg_mul]
    exact abs_lt.1 h2
  refine (Cutoff.lowerTailGood_summable h n m).of_norm_bounded fun r ↦ ?_
  rw [Real.norm_eq_abs]
  exact Cutoff.abs_entry_le_localCubeControl n _ hx i j

theorem coeffField_rotation (M : ABKModel d) (hI : IsRotationInvariant M)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ) (ω : ℤ → ShellField d) :
    DirichletMap.rigidPull R.1 0 (coeffField M.nu m ω) =
      (coeffField M.nu m (rotateEnvironment R.1 ω) : CoeffField d) := by
  funext x
  have hν : matTranspose R.1 * (M.nu • (1 : Mat d)) * R.1 = M.nu • (1 : Mat d) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      show matTranspose R.1 * R.1 = 1 from (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2]
  have hgood := (shellLaw_invariant M hI 0 R.1 R.2).2.2.2 ω
  by_cases h : Cutoff.LowerTailGood ω
  · have h' := hgood.2 h
    have hval (η : ℤ → ShellField d) (hη : Cutoff.LowerTailGood η) (z : Vec d) :
        coeffField M.nu m η z = M.nu • (1 : Mat d) + Cutoff.cutoff m ⟨η, hη⟩ z := by
      rw [coeffField, dite_eq_left hη]
      exact Cutoff.coefficientCutoff_apply M.nu m ⟨η, hη⟩ z
    rw [DirichletMap.rigidPull, add_zero, hval ω h, hval _ h', Matrix.mul_add,
      Matrix.add_mul, hν]
    refine congrArg _ ?_
    ext i j
    have hentry (A : Mat d) : (matTranspose R.1 * A * R.1) i j =
        ∑ b, ∑ a, R.1 a i * A a b * R.1 b j := by
      simp only [Matrix.mul_apply, matTranspose, Matrix.transpose_apply, Finset.sum_mul]
    have hterm (r : ℕ) : rotateEnvironment R.1 ω (m - r) x i j =
        ∑ b, ∑ a, R.1 a i * ω (m - r) (matVecMul R.1 x) a b * R.1 b j := by
      rw [rotateEnvironment, conjShell_apply, hentry]
    rw [hentry]
    simp only [Cutoff.cutoff_apply_entry, hterm]
    have hs (a b : Fin d) : Summable fun r : ℕ ↦
        R.1 a i * ω (m - r) (matVecMul R.1 x) a b * R.1 b j :=
      ((summable_entry h m _ a b).mul_left _).mul_right _
    rw [Summable.tsum_finsetSum fun b _ ↦ summable_sum fun a _ ↦ hs a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Summable.tsum_finsetSum fun a _ ↦ hs a b]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [tsum_mul_right, tsum_mul_left]
  · have h' := mt hgood.1 h
    simp only [DirichletMap.rigidPull, coeffField, dite_eq_right h, dite_eq_right h',
      RegCoeffField.constRegCoeffField_apply]
    exact hν

/-- Theorem 9.3 (rotation law). The pulled-back solution is the unrotated solution with rotated
slope on a measure-preserving rotation of the environment. The equality is between the spatial
almost-everywhere representatives of the Dirichlet solutions. -/
theorem solutionFun_rotation_law (M : ABKModel d) (hI : IsRotationInvariant M)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ) (e : Vec d) :
    haveI := neZero_of_model M
    MeasurePreserving (rotateEnvironment R.1) M.P.toMeasure M.P.toMeasure ∧
    ∀ ω : ℤ → ShellField d,
      (fun x ↦ solutionFun (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m)
        (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2)
        e 0 (matVecMul R.1 x)) =ᵐ[volume.restrict (cube (0 : Vec d) m)]
      harmonicCubeFun M 0 m (rotateEnvironment R.1 ω) (matVecMul (matTranspose R.1) e) := by
  let := neZero_of_model M
  refine ⟨(shellLaw_invariant M hI 0 R.1 R.2).2.1, fun ω ↦ ?_⟩
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2
  have h := DirichletMap.solutionFun_rigidPull R.2 0 m ha e
  have heq := coeffField_rotation M hI R m ω
  have hrepl (b : CoeffField d) (hb : IsUniformlyElliptic (cube (0 : Vec d) m) b)
      (h : b = (coeffField M.nu m (rotateEnvironment R.1 ω) : CoeffField d)) :
      solutionFun (cube (0 : Vec d) m)
        ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩ b hb
        (matVecMul (matTranspose R.1) e) 0 =
      harmonicCubeFun M 0 m (rotateEnvironment R.1 ω) (matVecMul (matTranspose R.1) e) := by
    subst b
    rfl
  change _ =ᵐ[_] _
  have hh := hrepl _ (DirichletMap.isUniformlyElliptic_rigidPull R.2
    (DirichletMap.cube_zero_eq_preimage_rotCube R.2 0 m) ha) heq
  have hzero : matVecMul R.1 (0 : Vec d) = 0 := Matrix.mulVec_zero _
  have hdot : vecDot e (0 : Vec d) = 0 := dotProduct_zero _
  simpa only [add_zero, hzero, hdot, hh] using h

end AZCondensed.Increments
