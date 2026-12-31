module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Response
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Algsuperdiff.Section3.Cutoff.Control

/-! # Measurability and rotation of the count paths, AZ 05:237 -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem count_averageMat_integral {U : Set (Vec d)} {f : CoeffField d}
    (hf : IntegrableOn f U volume) :
    volumeAverageMat U f = (volume U).toReal⁻¹ • ∫ x in U, f x := by
  ext i j
  exact congrArg ((volume U).toReal⁻¹ * ·)
    (((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).integral_comp_comm hf)

omit [NeZero d] in
theorem count_rotation_measure {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) :
    MeasurableEmbedding (matVecMul R) ∧
      MeasurePreserving (matVecMul R) (volume.restrict (cube x l)) (volume.restrict (rotCube R x l)) := by
  have hc (A : Mat d) : Continuous (matVecMul A) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  have hS : MeasurableEmbedding (matVecMul R) := (Homeomorph.mk
    ⟨matVecMul R, matVecMul (matTranspose R), matVecMul_transpose_matVecMul hR,
      matVecMul_matVecMul_transpose hR⟩ (hc R) (hc _)).measurableEmbedding
  have hpre : matVecMul R ⁻¹' rotCube R x l = cube x l := by
    simpa only [zero_add, add_zero] using preimage_rigid_rotCube hR 0 x l
  exact ⟨hS, hpre ▸ (measurePreserving_matVecMul_orthogonal hR).restrict_preimage_emb hS _⟩

omit [NeZero d] in
theorem count_averageMat_linear {U : Set (Vec d)} {f : CoeffField d}
    (hf : IntegrableOn f U volume) (C : Mat d →L[ℝ] Mat d) :
    volumeAverageMat U (C ∘ f) = C (volumeAverageMat U f) := by
  have hi : IntegrableOn (C ∘ f) U volume := C.integrable_comp hf
  calc
    _ = (volume U).toReal⁻¹ • ∫ y in U, C (f y) := count_averageMat_integral hi
    _ = (volume U).toReal⁻¹ • C (∫ y in U, f y) :=
      congrArg ((volume U).toReal⁻¹ • ·) (C.integral_comp_comm hf)
    _ = C ((volume U).toReal⁻¹ • ∫ y in U, f y) := (C.map_smul ..).symm
    _ = _ := congrArg C (count_averageMat_integral hf).symm

omit [NeZero d] in
theorem count_averageMat_rigid {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) {f : CoeffField d} (hf : IntegrableOn f (rotCube R x l) volume) :
    volumeAverageMat (cube x l) (rigidPull R 0 f) =
      matTranspose R * volumeAverageMat (rotCube R x l) f * R := by
  let V := rotCube R x l
  let C := ((mulRightLinearMap (Fin d) ℝ R).comp
    (mulLeftLinearMap (Fin d) ℝ (matTranspose R))).toContinuousLinearMap
  obtain ⟨hS, hmp⟩ := count_rotation_measure hR x l
  have hfg : IntegrableOn (f ∘ matVecMul R) (cube x l) volume :=
    (hmp.integrable_comp hf.aestronglyMeasurable).2 hf
  have he : rigidPull R 0 f = C ∘ (f ∘ matVecMul R) := by
    funext y
    simp only [rigidPull, add_zero]
    rfl
  have havg : volumeAverageMat (cube x l) (f ∘ matVecMul R) = volumeAverageMat V f := calc
    _ = (volume (cube x l)).toReal⁻¹ • ∫ y in cube x l, (f ∘ matVecMul R) y :=
      count_averageMat_integral hfg
    _ = (volume V).toReal⁻¹ • ∫ y in V, f y := by
      exact congrArg₂ (· • ·) (congrArg (fun v : ℝ≥0∞ ↦ v.toReal⁻¹) (by simpa only [zero_add] using volume_cube_eq_rotCube hR 0 x l :
        volume (cube x l) = volume V))
        (hmp.integral_comp hS f)
    _ = _ := (count_averageMat_integral hf).symm
  rw [he, count_averageMat_linear hfg C, havg]
  rfl

/-- Pulling a rotated path back to the original coordinates preserves each
path error when the environment is transformed at the same time. -/
theorem pathError_rotation_pullback {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ) (ω : ℤ → ShellField d) (x : Vec d) (l m : ℤ) :
    pathError ν σbar T R ω x l m = pathError ν σbar T 1 (envPull R 0 ω) x l m := by
  let c := pathCentre T l x
  let V := rotCube R c l
  let f : CoeffField d := fun z ↦ coeffField ν m ω z - coeffField ν l ω z
  let b : CoeffField d := fun z ↦ coeffField ν m ω z - volumeAverageMat V f
  have hfcont : Continuous f := (continuous_coeffField ν m ω).sub (continuous_coeffField ν l ω)
  have hf : IntegrableOn f V volume :=
    (hfcont.continuousOn.integrableOn_compact (rotCube_isDomain hR c l).2.1.isCompact_closure).mono_set
      subset_closure
  have hp := count_averageMat_rigid hR c l hf
  have hfg : rigidPull R 0 f = fun z ↦
      coeffField ν m (envPull R 0 ω) z - coeffField ν l (envPull R 0 ω) z := by
    rw [← rigidPull_coeffField hR 0 ν m ω, ← rigidPull_coeffField hR 0 ν l ω]
    funext z
    simp only [f, rigidPull, Matrix.mul_sub, Matrix.sub_mul]
  have hb : rigidPull R 0 b = fun z ↦ coeffField ν m (envPull R 0 ω) z -
      volumeAverageMat (cube c l)
        (fun y ↦ coeffField ν m (envPull R 0 ω) y - coeffField ν l (envPull R 0 ω) y) := by
    rw [← hfg, hp, ← rigidPull_coeffField hR 0 ν m ω]
    funext z
    simp only [b, V, rigidPull, Matrix.mul_sub, Matrix.sub_mul]
  have h := homogError_rigidPull (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) R c 0 l b
    (1 / 32) .infinity (.finite 2) (σbar l)
  have hR₁ : R * (1 : Mat d) = R := mul_one R
  rw [hR₁, matVecMul_zero, add_zero, hb] at h
  simpa only [pathError, compare_rotCube_one, homogErrorS, c, b, f, V] using h.symm

omit [NeZero d] in
theorem count_measurable_coeffEntry (ν : ℝ) (m : ℤ) (x : Vec d) (i j : Fin d) :
    Measurable (fun ω : ℤ → ShellField d ↦ coeffField ν m ω x i j) :=
  measurable_coeffField_entry_of ν m x (Cutoff.measurableSet_lowerTailGoodSet d)
    (fun L _ i j ↦ (ShellField.measurable_eval_entry x i j).comp (measurable_pi_apply L)) i j

/-- Measurability of each error in a path for the full shell-sequence law. -/
theorem measurable_pathError {ν : ℝ} (hν : 0 < ν) (σbar : ℤ → ℝ) (T : Finset ℤ)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l m : ℤ) (hσ : 0 < σbar l) :
    Measurable (fun ω : ℤ → ShellField d ↦ pathError ν σbar T R ω x l m) := by
  let c := pathCentre T l x
  let U := rotCube R c l
  let f (ω : ℤ → ShellField d) : CoeffField d := fun z ↦ coeffField ν m ω z - coeffField ν l ω z
  let H (ω : ℤ → ShellField d) := volumeAverageMat U (f ω)
  have hfc (ω : ℤ → ShellField d) : Continuous (f ω) :=
    (continuous_coeffField ν m ω).sub (continuous_coeffField ν l ω)
  have hfm (z : Vec d) (i j : Fin d) : Measurable (fun ω ↦ f ω z i j) :=
    (count_measurable_coeffEntry ν m z i j).sub (count_measurable_coeffEntry ν l z i j)
  have hHm (i j : Fin d) : Measurable (fun ω ↦ H ω i j) := by
    have hu := measurable_uncurry_of_continuous_of_measurable
      (u := fun z ω ↦ f ω z i j) (fun ω ↦ (hfc ω).matrix_elem i j) (fun z ↦ hfm z i j)
    have h := (hu.comp measurable_swap).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict U)
    exact measurable_const.mul h.measurable
  have hfs (ω : ℤ → ShellField d) (z : Vec d) (i j : Fin d) : f ω z j i = -f ω z i j := by
    change coeffField ν m ω z j i - coeffField ν l ω z j i =
      -(coeffField ν m ω z i j - coeffField ν l ω z i j)
    linarith only [coeffField_add_swap ν m ω z i j, coeffField_add_swap ν l ω z i j]
  have hHs (ω : ℤ → ShellField d) : matTranspose (H ω) = -H ω := by
    ext i j
    change volumeAverage U (fun z ↦ f ω z j i) = -volumeAverage U (fun z ↦ f ω z i j)
    rw [show (fun z ↦ f ω z j i) = (fun z ↦ -f ω z i j) from funext (fun z ↦ hfs ω z i j),
      volumeAverage, volumeAverage, integral_neg, mul_neg]
  let b (ω : ℤ → ShellField d) : CoeffField d := fun z ↦ coeffField ν m ω z - H ω
  have hba (ω : ℤ → ShellField d) : IsUniformlyElliptic U (b ω) := by
    let hU := rotCube_isDomain hR c l
    have hn : matTranspose (-H ω) = -(-H ω) := by
      change (-H ω).transpose = -(-H ω)
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg (hHs ω)
    have h := @IsUniformlyElliptic.add_constant_skew d U _ (coeffField_isUniformlyElliptic hν m ω hU.2.1)
      (isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne) _ hn
    simpa only [sub_eq_add_neg, b] using h
  refine measurable_homogErrorS_of (A := b) hν hR c l
    (fun ω i j ↦ ((continuous_coeffField ν m ω).matrix_elem i j).sub continuous_const) ?_
    (fun _ _ _ z _ i j ↦ (count_measurable_coeffEntry ν m z i j).sub (hHm i j))
    hba (by norm_num) hσ
  intro ω z i j
  have hu := congrFun (congrFun (hHs ω) i) j
  change H ω j i = -H ω i j at hu
  change coeffField ν m ω z i j - H ω i j + (coeffField ν m ω z j i - H ω j i) = _
  linarith only [hu, coeffField_add_swap ν m ω z i j]

/-- The window excess count is measurable for arbitrary spatial subsets.
Only membership of fixed lattice points in the subset enters its definition. -/
theorem measurable_badScaleCount {ν : ℝ} (hν : 0 < ν) (σbar : ℤ → ℝ) (hσ : ∀ l, 0 < σbar l)
    (T : Finset ℤ) {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (l₁ m : ℤ) (Z : Set (Vec d)) (ϑ : ℝ) (ε : ℤ → ℝ) :
    Measurable (fun ω : ℤ → ShellField d ↦ badScaleCount ν σbar T R ω l₁ m Z ϑ ε) := by
  classical
  refine Measurable.iSup fun l₀ ↦ Measurable.iSup fun _ ↦ Measurable.iSup fun z ↦
    Measurable.iSup fun _ ↦ ENNReal.measurable_ofReal.comp (Measurable.sub_const ?_ _)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.measurable_fun_sum _ fun l _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_const (measurable_pathError hν σbar T hR _ l m (hσ l))

end AnomalousScaling
