module

public import QuenchedIntermittency.Frozen.Defs.annulusError
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Model.Basic.Elliptic
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Response
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

import QuenchedIntermittency.Ext.Upd.Annulus.CellSplit

/-! # Measurability and joint translation law of bounded-shell annulus errors

The finite `(2,2)` averages use the scalar-comparator coarse response. Translation
acts on the whole environment, so one pushforward identity handles every annulus
at once (`sections/10-bounded.tex:29,72–76`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem boundedCellError_translate (M : ABKModel d) (x z : Vec d) (n : ℤ)
    (ω : ℤ → ShellField d) :
    boundedCellError M x n (envPull 1 z ω) = boundedCellError M (x + z) n ω := by
  let := neZero_of_model M
  have h₁ : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  unfold boundedCellError
  rw [← rigidPull_coeffField h₁, homogError_rigidPull h₁, mul_one]
  rw [show matVecMul (matTranspose (1 : Mat d)) z = z by
    change (1 : Mat d).transpose.mulVec z = z
    rw [Matrix.transpose_one, Matrix.one_mulVec]]

private theorem centered_family [NeZero d] (M : ABKModel d) (n : ℤ)
    (ω : ℤ → ShellField d) :
    let a := (coeffField M.nu (n - 2) ω).toFun
    rigidPull 1 0 a = a ∧ IsFamilyOn (cubeFamily n a) n a := by
  intro a
  have hpull : rigidPull 1 0 a = a := by
    funext y
    simp only [rigidPull, matTranspose, Matrix.transpose_one, add_zero,
      Matrix.one_mul, Matrix.mul_one]
    rw [show matVecMul (1 : Mat d) y = y from Matrix.one_mulVec y]
  refine ⟨hpull, isFamilyOn_cubeFamily ?_⟩
  rw [← hpull]
  have h₁ : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  apply exists_isFamilyOn_rigidPull h₁
  exact coeffField_isUniformlyElliptic M.nu_pos _ _ (rotCube_isDomain h₁ 0 n).2.1

/-- Every bounded-shell cell error is measurable under the environment sigma-algebra. -/
theorem measurable_boundedCellError (M : ABKModel d) (z : Vec d) (n : ℤ) :
    Measurable (boundedCellError M z n) := by
  let := neZero_of_model M
  have hσ : 0 < sigmaBar M (n - 2) := (Annealed.sigmaBar M (n - 2)).2
  have hcenter : Measurable (boundedCellError M 0 n) := by
    let a (ω : ℤ → ShellField d) : CoeffField d := (coeffField M.nu (n - 2) ω).toFun
    have hpull (ω : ℤ → ShellField d) : rigidPull 1 0 (a ω) = a ω := (centered_family M n ω).1
    have hF (ω : ℤ → ShellField d) : IsFamilyOn (cubeFamily n (a ω)) n (a ω) :=
      (centered_family M n ω).2
    have hQ (j : ℕ) (Q : TriadicCube d)
        (hQ : Q ∈ descendantsAtScale (originCube d n) ((originCube d n).scale - j)) :
        Measurable fun ω ↦ normalizedBlockResponseMax Q (cubeFamily n (a ω))
          (sigmaBar M (n - 2) • (1 : Mat d)) := by
      have he (ω : ℤ → ShellField d) :
          normalizedBlockResponseMax Q (cubeFamily n (a ω)) (sigmaBar M (n - 2) • (1 : Mat d)) =
            coarseJ (openCubeSet Q) (a ω) (sigmaBar M (n - 2)) := by
        rw [normalizedBlockResponseMax_eq_coarseJ _ _ hσ]
        exact coarseJ_congr_ae ((hF ω).coeffOn_aeeq (by change n - (j : ℤ) ≤ n; lia) hQ) _
      simp only [he]
      exact measurable_coarseJ_of (A := a) M.nu_pos (isOpenBoundedConvexDomain_openCubeSet Q)
        (openCubeSet_nonempty Q) (fun ω i j ↦ (continuous_coeffField M.nu _ ω).matrix_elem i j)
        (coeffField_add_swap M.nu _) (fun y _ i j ↦
          (measurable_apply_entry y i j).comp (measurable_coeffField M.nu _)) _
    unfold boundedCellError homogError
    simp only [show ∀ ω, rigidPull 1 0 (fun y ↦ coeffField M.nu (n - 2) ω y) = a ω from hpull,
      Book.Ch02.HomogenizationErrorOnCube, Book.Ch02.HomogenizationError,
      Book.Ch02.HomogenizationErrorFinite, Book.Ch02.scaleResponseAtScale, finsetAverageReal]
    refine Measurable.pow_const (γ := ℝ) ?_ _
    apply Measurable.tsum
    intro j
    apply Measurable.const_mul
    refine Measurable.pow_const (γ := ℝ) ?_ _
    refine Measurable.pow_const (γ := ℝ) ?_ _
    exact measurable_const.mul
      (Finset.measurable_fun_sum _ fun Q hmem ↦ (hQ j Q hmem).pow_const (_ : ℝ))
  have he : boundedCellError M z n = boundedCellError M 0 n ∘ envPull 1 z := by
    funext ω
    simpa only [Function.comp_apply, zero_add] using (boundedCellError_translate M 0 z n ω).symm
  rw [he]
  exact hcenter.comp (measurable_envPull 1 z)

/-- The probability of a cell-error event is independent of its centre. -/
theorem cellError_tail_translate (M : ABKModel d) (hrot : IsRotationInvariant M)
    (z : Vec d) (n : ℤ) (u : ℝ) :
    M.P.toMeasure {ω | u < boundedCellError M z n ω} =
      M.P.toMeasure {ω | u < boundedCellError M 0 n ω} := by
  let S := {ω | u < boundedCellError M 0 n ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_boundedCellError M 0 n)
  have he : envPull 1 z ⁻¹' S = {ω | u < boundedCellError M z n ω} := by
    ext ω
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, boundedCellError_translate, zero_add]
  rw [← he, ← Measure.map_apply (measurable_envPull 1 z) hS, map_envPull M hrot (one_mem _)]

/-- The cell observable at the origin has the descendant-response split. -/
theorem boundedCellError_sq_split (M : ABKModel d) [NeZero d] (n : ℤ)
    (L : ℕ) (ω : ℤ → ShellField d) :
    let A j := descendantsAverage (originCube d n) j (fun P ↦
      coarseJ (openCubeSet P) (coeffField M.nu (n - 2) ω).toFun (sigmaBar M (n - 2)))
    boundedCellError M 0 n ω ^ 2 ≤ A L +
      ∑' j : ℕ, Homogenization.geometricWeight (1 / 32) 2 (j + L) * A (j + L) := by
  intro A
  let a := (coeffField M.nu (n - 2) ω).toFun
  let σ := sigmaBar M (n - 2)
  let F := cubeFamily n a
  have hσ : 0 < σ := (Annealed.sigmaBar M (n - 2)).2
  obtain ⟨hpull, hF⟩ := centered_family M n ω
  have hA (j : ℕ) : descendantsAverage (originCube d n) j
      (fun P ↦ normalizedBlockResponseMax P F (σ • (1 : Mat d))) = A j := by
    dsimp only [A, descendantsAverage]
    apply congrArg ((fun x : ℝ ↦ ((descendantsAtDepth (originCube d n) j).card : ℝ)⁻¹ * x))
    apply Finset.sum_congr rfl
    intro P hP
    have hj : (n - (j : ℤ)) ≤ (originCube d n).scale := by change n - (j : ℤ) ≤ n; lia
    have hscale : descendantsAtScale (originCube d n) (n - j) = descendantsAtDepth (originCube d n) j := by
      rw [descendantsAtScale_eq_descendantsAtDepth _ hj]
      congr 1
      change (n - (n - (j : ℤ))).toNat = j
      omega
    rw [normalizedBlockResponseMax_eq_coarseJ _ _ hσ]
    exact coarseJ_congr_ae (hF.coeffOn_aeeq hj (hscale.symm ▸ hP)) _
  have h := homogenizationError_sq_split (originCube d n) (s := 1 / 32)
    (by norm_num) F (σ • (1 : Mat d)) L
  dsimp only at h
  simp only [hA] at h
  unfold boundedCellError homogError
  rw [show rigidPull 1 0 (fun x ↦ coeffField M.nu (n - 2) ω x) = a from hpull]
  exact h

/-- The annular series of finite-scale maxima is measurable as an extended-real observable. -/
theorem measurable_annulusError (M : ABKModel d) (ι : ℤ) (z : Vec d) :
    Measurable (annulusError M ι z) := by
  unfold annulusError
  exact Measurable.tsum fun j ↦ measurable_const.mul (Measurable.iSup fun y ↦
    Measurable.iSup fun _ ↦ ENNReal.measurable_ofReal.comp
      (measurable_boundedCellError M _ _))

/-- The joint annealed law of the translated annulus family. -/
theorem annulusError_joint_law (M : ABKModel d) (hrot : IsRotationInvariant M) :
    ∀ z : Vec d,
      Measure.map (fun ω (ι : ℤ) ↦ annulusError M ι z ω) M.P.toMeasure =
        Measure.map (fun ω (ι : ℤ) ↦ annulusError M ι 0 ω) M.P.toMeasure := by
  intro z
  have he : (fun ω (ι : ℤ) ↦ annulusError M ι z ω) =
      (fun ω (ι : ℤ) ↦ annulusError M ι 0 ω) ∘ envPull 1 z := by
    funext ω ι
    simp only [Function.comp_apply, annulusError, zero_add, boundedCellError_translate, add_comm z]
  rw [he, ← Measure.map_map (Measurable.of_eval fun ι ↦ measurable_annulusError M ι 0)
    (measurable_envPull 1 z), map_envPull M hrot (one_mem _)]

end QuenchedIntermittency
