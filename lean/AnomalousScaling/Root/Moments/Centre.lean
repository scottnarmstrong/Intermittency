module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.coeffField
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Solution
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Root.Defs.Stability
import AnomalousScaling.Frozen.rotCube_isDomain
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! # The constant skew shift in the error near a root -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- The shift H_{Q,L} in AZ 07:102 for Q = R(x + □_i). -/
@[expose] noncomputable def rootCutoffShift (ν : ℝ) (R : Mat d) (x : Vec d) (i L : ℤ)
    (ω : Cutoff.ShellSeq d) : Mat d :=
  if i ≤ L then volumeAverageMat (rotCube R x i)
    (fun z ↦ coeffField ν L ω z - coeffField ν i ω z) else 0

private theorem rootCutoffShift_swap (ν : ℝ) (R : Mat d) (x : Vec d) (i L : ℤ)
    (ω : Cutoff.ShellSeq d) (a b : Fin d) :
    rootCutoffShift ν R x i L ω a b + rootCutoffShift ν R x i L ω b a = 0 := by
  by_cases h : i ≤ L
  · have he : (fun z ↦ (coeffField ν L ω z - coeffField ν i ω z) b a) =
        fun z ↦ -(coeffField ν L ω z - coeffField ν i ω z) a b := by
      funext z
      simp only [Matrix.sub_apply]
      linarith only [coeffField_add_swap ν L ω z a b, coeffField_add_swap ν i ω z a b]
    simp only [rootCutoffShift, ite_eq_left h, volumeAverageMat, volumeAverage]
    rw [he, integral_neg, mul_neg, add_neg_cancel]
  · simp [rootCutoffShift, h]

private theorem rootCutoffShift_measurable {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (ν : ℝ) (x : Vec d) (i L : ℤ) (a b : Fin d) :
    Measurable fun ω : Cutoff.ShellSeq d ↦ rootCutoffShift ν R x i L ω a b := by
  by_cases h : i ≤ L
  · simp only [rootCutoffShift, ite_eq_left h, volumeAverageMat, volumeAverage]
    let Q := rotCube R x i
    have hQ := rotCube_isDomain hR x i
    have : IsFiniteMeasure (volume.restrict Q) :=
      isFiniteMeasure_restrict.2 hQ.2.1.measure_lt_top.ne
    let f (z : Vec d) (ω : Cutoff.ShellSeq d) := (coeffField ν L ω z - coeffField ν i ω z) a b
    have hm (z) : StronglyMeasurable (f z) :=
      (((measurable_apply_entry z a b).comp (measurable_coeffField ν L)).sub
        ((measurable_apply_entry z a b).comp (measurable_coeffField ν i))).stronglyMeasurable
    have hh : StronglyMeasurable (Function.uncurry f) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun ω ↦ ((continuous_coeffField ν L ω).sub (continuous_coeffField ν i ω)).matrix_elem a b) hm
    exact hh.integral_prod_left'.measurable.const_mul _
  · simp only [rootCutoffShift, ite_eq_right h]
    exact measurable_const

/-- Subtracting the canonical skew shift preserves uniform ellipticity on the observation cube. -/
theorem rootAdjusted_elliptic {ν : ℝ} (hν : 0 < ν) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (i L : ℤ) (ω : Cutoff.ShellSeq d) :
    IsUniformlyElliptic (rotCube R x i)
      (fun z ↦ coeffField ν L ω z - rootCutoffShift ν R x i L ω) := by
  refine isUniformlyElliptic_rotCube_of_continuousOn hR hν
    ((continuous_coeffField ν L ω).sub continuous_const).continuousOn fun z _ ↦ ?_
  ext a b
  simp only [symmPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h := coeffField_add_swap ν L ω z a b
  have hh := rootCutoffShift_swap ν R x i L ω a b
  linarith only [h, hh]

/-- The error of the adjusted field on an arbitrary rotated cube is measurable. -/
theorem measurable_rootAdjustedError [NeZero d] {ν : ℝ} (hν : 0 < ν) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (i L : ℤ) {s σ : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) :
    Measurable fun ω : Cutoff.ShellSeq d ↦ homogErrorS s R x i
      (fun z ↦ coeffField ν L ω z - rootCutoffShift ν R x i L ω) σ := by
  refine measurable_homogErrorS_of hν hR x i
    (fun ω a b ↦ ((continuous_coeffField ν L ω).sub continuous_const).matrix_elem a b)
    (fun ω z a b ↦ ?_) (fun _ _ _ z _ a b ↦ ?_)
    (rootAdjusted_elliptic hν hR x i L) hs hσ
  · change (coeffField ν L ω z a b - rootCutoffShift ν R x i L ω a b) +
        (coeffField ν L ω z b a - rootCutoffShift ν R x i L ω b a) = 2 * ν * (1 : Mat d) a b
    linarith only [coeffField_add_swap ν L ω z a b, rootCutoffShift_swap ν R x i L ω a b]
  · exact ((measurable_apply_entry z a b).comp (measurable_coeffField ν L)).sub
      (rootCutoffShift_measurable hR ν x i L a b)

private theorem rootAverage_eq_smul {Q : Set (Vec d)} {f : Vec d → Mat d}
    (hf : IntegrableOn f Q volume) :
    volumeAverageMat Q f = (volume Q).toReal⁻¹ • ∫ z in Q, f z := by
  ext a b
  have h := ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap).integral_comp_comm hf
  exact congrArg ((volume Q).toReal⁻¹ * ·) h

private theorem rootAverage_rigidPull {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (i : ℤ)
    {f : Vec d → Mat d} (hf : Continuous f) :
    volumeAverageMat (cube 0 i) (rigidPull R x f) =
      matTranspose R * volumeAverageMat (rotCube R x i) f * R := by
  let T (z : Vec d) := matVecMul R (z + x)
  let A : Mat d →L[ℝ] Mat d :=
    (((mulRightLinearMap (Fin d) ℝ R).comp
      (mulLeftLinearMap (Fin d) ℝ (matTranspose R))).toContinuousLinearMap)
  have hmp := measurePreserving_cubeMotion hR x (cube_zero_eq_preimage_rotCube hR x i)
  have hE : MeasurableEmbedding T := by
    let F : Vec d ≃ₜ Vec d := (Homeomorph.addRight x).trans
      (Homeomorph.mk ⟨matVecMul R, matVecMul (matTranspose R), matVecMul_transpose_matVecMul hR,
        matVecMul_matVecMul_transpose hR⟩ ((Matrix.mulVecLin R).continuous_of_finiteDimensional)
      ((Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional))
    exact F.measurableEmbedding
  have hQ := rotCube_isDomain hR x i
  have hfi : IntegrableOn f (rotCube R x i) volume :=
    (hf.continuousOn.integrableOn_compact hQ.2.1.isCompact_closure).mono_set subset_closure
  have hAi : IntegrableOn (rigidPull R x f) (cube 0 i) volume :=
    (hmp.integrable_comp (A.integrable_comp hfi).aestronglyMeasurable).2 (A.integrable_comp hfi)
  have hvol : volume (cube (0 : Vec d) i) = volume (rotCube R x i) := by
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using hmp.measure_preimage (s := Set.univ)
      MeasurableSet.univ.nullMeasurableSet
  have hF : rigidPull R x f = fun z ↦ A (f (T z)) := rfl
  have hmap : (∫ z in rotCube R x i, A (f z)) = A (∫ z in rotCube R x i, f z) :=
    A.integral_comp_comm hfi
  rw [rootAverage_eq_smul hAi, rootAverage_eq_smul hfi, hvol, hF,
    hmp.integral_comp hE (fun z ↦ A (f z)), hmap, ← map_smul]
  change A ((volume (rotCube R x i)).toReal⁻¹ • ∫ z in rotCube R x i, f z) =
    matTranspose R * ((volume (rotCube R x i)).toReal⁻¹ • ∫ z in rotCube R x i, f z) * R
  rfl

/-- The adjusted error becomes the centred, unrotated error under the pullback of the sample. -/
theorem rootAdjustedError_pull [NeZero d] (ν : ℝ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (i L : ℤ)
    (ω : Cutoff.ShellSeq d) (s σ : ℝ) :
    homogErrorS s R x i (fun z ↦ coeffField ν L ω z - rootCutoffShift ν R x i L ω) σ =
      homogErrorS s 1 0 i (fun z ↦ coeffField ν L (envPull R x ω) z -
        rootCutoffShift ν 1 0 i L (envPull R x ω)) σ := by
  have hsub (g h : CoeffField d) :
      rigidPull R x (fun z ↦ g z - h z) = fun z ↦ rigidPull R x g z - rigidPull R x h z := by
    funext z
    simp only [rigidPull, Matrix.mul_sub, Matrix.sub_mul]
  have hH : matTranspose R * rootCutoffShift ν R x i L ω * R =
      rootCutoffShift ν 1 0 i L (envPull R x ω) := by
    by_cases h : i ≤ L
    · simp only [rootCutoffShift, ite_eq_left h]
      have hR1 : rotCube (1 : Mat d) 0 i = cube (0 : Vec d) i := by
        have h1 : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
        rw [rotCube, h1, Set.image_id]
      rw [hR1, ← rigidPull_coeffField hR, ← rigidPull_coeffField hR, ← hsub]
      exact (rootAverage_rigidPull hR x i
        ((continuous_coeffField ν L ω).sub (continuous_coeffField ν i ω))).symm
    · simp [rootCutoffShift, h]
  have hb : rigidPull R x (fun z ↦ coeffField ν L ω z - rootCutoffShift ν R x i L ω) =
      fun z ↦ coeffField ν L (envPull R x ω) z - rootCutoffShift ν 1 0 i L (envPull R x ω) := by
    rw [hsub, rigidPull_coeffField hR]
    exact congrArg (fun H ↦ fun z ↦ coeffField ν L (envPull R x ω) z - H) hH
  unfold homogErrorS
  rw [← hb, homogError_rigidPull (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))]
  rw [mul_one, show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one,
    show matVecMul (1 : Mat d) x = x from Matrix.one_mulVec x, zero_add]

end AnomalousScaling.Root
