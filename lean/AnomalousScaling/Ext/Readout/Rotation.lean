module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Solution

/-! # Joint measurability of rotated cutoff errors and responses -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Readout

variable {d : ℕ} [NeZero d]

/-- The response at fixed physical slopes is jointly measurable in the rotation and
the shell environment. Pullback rotates the slopes together with the field. -/
theorem measurable_rotatedCutoff_responseJ {ν : ℝ} (hν : 0 < ν)
    (x : Vec d) (l m : ℤ) (p q : Vec d) :
    Measurable fun z : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      ResponseJ (rotCube z.1.1 x l) p q (coeffField ν m z.2).toFun := by
  let Ω := Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d)
  let U := rotCube (1 : Mat d) x l
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hU := rotCube_isDomain h1 x l
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hU.2.1.isCompact_closure
  let A (z : Ω) : CoeffField d := (coeffField ν m (envPull z.1.1 0 z.2)).toFun
  let b (z : Ω) : SkewField ν (closure U) :=
    ⟨⟨fun y i j ↦ A z y.1 i j, continuous_pi fun i ↦ continuous_pi fun j ↦
        ((continuous_coeffField ν m _).matrix_elem i j).comp continuous_subtype_val⟩,
      fun y ↦ coeffField_add_swap ν m _ y.1⟩
  have hb : Measurable b := Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.2 fun y ↦
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_coeffField_envPull ν m y.1 i j)
  let P (v : Vec d) (z : Ω) := matVecMul (matTranspose z.1.1) v
  have hP (v : Vec d) : Measurable (P v) :=
    ((continuous_subtype_val.matrix_transpose.matrix_mulVec (continuous_const (y := v))).measurable).comp
      measurable_fst
  have he (z : Ω) : ResponseJ (rotCube z.1.1 x l) p q (coeffField ν m z.2).toFun =
      ResponseJ U (P p z) (P q z) (skewExt (b z)) := by
    have hr : ResponseJ (rotCube z.1.1 x l) p q (coeffField ν m z.2).toFun =
        ResponseJ U (P p z) (P q z) (A z) := by
      simpa only [U, compare_rotCube_one, zero_vadd, rotCube, P, A, rigidPull_coeffField z.1.2] using
        responseJ_image_rigid z.1.2 0 (cube x l) p q (coeffField ν m z.2).toFun
    rw [hr]
    refine responseJ_congr_ae ((ae_restrict_iff' hU.1.measurableSet).2
      (ae_of_all _ fun y hy ↦ ?_)) _ _
    simp only [skewExt, dite_eq_left (subset_closure hy : y ∈ closure U)]
    rfl
  simp only [he]
  exact ((continuous_responseJ_skewExt (isOpenBoundedConvexDomain_rotCube h1 x l) hU.2.2 hν).measurable).comp
    (hb.prodMk ((hP p).prodMk (hP q)))

/-- Joint measurability of the two-sided response in the cube rotation and shell
environment, at fixed positive viscosity and any fixed translated center in cube coordinates. -/
theorem measurable_rotatedCutoff_coarseJ {ν : ℝ} (hν : 0 < ν)
    (x : Vec d) (l m : ℤ) (σ : ℝ) :
    Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      coarseJ (rotCube q.1.1 x l) (coeffField ν m q.2).toFun σ := by
  let A (q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d)) : CoeffField d :=
    (coeffField ν m (envPull q.1.1 0 q.2)).toFun
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have he (q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d)) :
      coarseJ (rotCube q.1.1 x l) (coeffField ν m q.2).toFun σ =
        coarseJ (rotCube 1 x l) (A q) σ := by
    dsimp only [A]
    rw [compare_rotCube_one, ← rigidPull_coeffField q.1.2]
    simpa only [zero_vadd, rotCube] using
      coarseJ_image_rigid q.1.2 0 (cube x l) (coeffField ν m q.2).toFun σ
  simp only [he]
  exact measurable_coarseJ_of (A := A) hν (isOpenBoundedConvexDomain_rotCube h1 x l)
    (rotCube_isDomain h1 x l).2.2 (fun q i j ↦ (continuous_coeffField ν m _).matrix_elem i j)
    (fun q ↦ coeffField_add_swap ν m _) (fun y _ i j ↦ measurable_coeffField_envPull ν m y i j) σ

/-- Joint measurability of the normalized error in the cube rotation and shell environment,
with the cutoff independent of the test scale. -/
theorem measurable_rotatedCutoff_homogErrorS {ν : ℝ} (hν : 0 < ν)
    (x : Vec d) (l m : ℤ) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    Measurable fun q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d) ↦
      homogErrorS s q.1.1 x l (coeffField ν m q.2).toFun σ := by
  let A (q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d)) : CoeffField d :=
    (coeffField ν m (envPull q.1.1 0 q.2)).toFun
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have he (q : Matrix.orthogonalGroup (Fin d) ℝ × (ℤ → ShellField d)) :
      homogErrorS s q.1.1 x l (coeffField ν m q.2).toFun σ =
        homogErrorS s 1 x l (A q) σ := by
    dsimp only [A]
    rw [homogErrorS, homogErrorS, ← rigidPull_coeffField q.1.2, homogError_rigidPull h1,
      mul_one, matVecMul_zero, add_zero]
  simp only [he]
  exact measurable_homogErrorS_of (A := A) hν h1 x l
    (fun q i j ↦ (continuous_coeffField ν m _).matrix_elem i j)
    (fun q ↦ coeffField_add_swap ν m _) (fun _ _ _ y _ i j ↦ measurable_coeffField_envPull ν m y i j)
    (fun q ↦ coeffField_isUniformlyElliptic hν m _ (rotCube_isDomain h1 x l).2.1) hs hσ

end AnomalousScaling.Readout
