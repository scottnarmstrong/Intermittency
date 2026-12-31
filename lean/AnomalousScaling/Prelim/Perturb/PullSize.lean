module

public import AnomalousScaling.Prelim.Defs.Weighted
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms
import Algsuperdiff.Section24.Sensitivity.Provider.Lambda.CubeRatio
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import Homogenization.Geometry.TriadicCubeTranslation
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Derivative bounds under a change of cube coordinates

Both derivative tensors use Euclidean operator norms. The affine pullback
introduces one dilation factor per derivative.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory MeasureTheory.Measure Filter
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open Algsuperdiff.Section24.Sensitivity.Provider.Lambda (matrixNorm_smul)
open Algsuperdiff.Section3.Provider.Stream (vecNorm_smul_real)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- Orthogonal pullback does not increase the Euclidean matrix norm. -/
theorem perturb_matrixNorm_rotate_le {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (M : Mat d) :
    matrixNorm (R.transpose * M * R) ≤ matrixNorm M := by
  rw [matrixNorm_eq_matrixOperatorNorm, matrixNorm_eq_matrixOperatorNorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (matrixOperatorNorm_nonneg M)
  intro v
  change vecNorm (matVecMul (R.transpose * M * R) v.ofLp) ≤ matrixOperatorNorm M * vecNorm v.ofLp
  rw [show matVecMul (R.transpose * M * R) v.ofLp =
      matVecMul (matTranspose R) (matVecMul M (matVecMul R v.ofLp)) from by
    change (R.transpose * M * R).mulVec v.ofLp = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl]
  rw [vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR)]
  exact (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm M _).trans_eq
    (congrArg _ (vecNorm_matVecMul_orthogonal hR _))

/-- The derivative tensors of the rigid, rescaled pullback obey the scaled
essential bounds from the original domain. -/
theorem perturb_pull_derivatives_le {U : Set (Vec d)} (hU : IsOpen U)
    {K : Vec d → Mat d} (hK : IsSkewW2Infty U K)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {k : ℤ} (hsub : rotCube R x k ⊆ U) (H : Mat d)
    {D T : ℝ} (hD : ∀ᵐ y ∂volume.restrict U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D)
    (hT : ∀ᵐ y ∂volume.restrict U, matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) y) ≤ T) :
    let V := openCubeSet (originCube d 0)
    let f := fun z ↦ rigidPull R x (fun y ↦ K y - H) ((3 : ℝ) ^ k • z)
    (∀ᵐ z ∂volume.restrict V, matrixDerivativeNorm (fderiv ℝ f z) ≤ (3 : ℝ) ^ k * D) ∧
    (∀ᵐ z ∂volume.restrict V,
      matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ f) z) ≤ ((3 : ℝ) ^ k) ^ 2 * T) := by
  intro V f
  let r : ℝ := (3 : ℝ) ^ k
  let A : Vec d →L[ℝ] Vec d := (Matrix.toLin' R).toContinuousLinearMap
  let P : Vec d →L[ℝ] Vec d := r • A
  let B : Mat d →L[ℝ] Mat d :=
    ((mulRightLinearMap (Fin d) ℝ R).comp
      (mulLeftLinearMap (Fin d) ℝ R.transpose)).toContinuousLinearMap
  let φ : Vec d → Vec d := fun z ↦ P z + A x
  let L : (Vec d →L[ℝ] Mat d) →L[ℝ] (Vec d →L[ℝ] Mat d) :=
    (ContinuousLinearMap.compL ℝ (Vec d) (Mat d) (Mat d) B).comp
      ((ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Mat d)).flip P)
  have hr : 0 < r := zpow_pos three_pos _
  have hφ (z : Vec d) : φ z = matVecMul R (r • z + x) := by
    change r • R.mulVec z + R.mulVec x = R.mulVec _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hmaps : Set.MapsTo φ V U := by
    intro z hz
    rw [hφ]
    refine hsub ⟨r • z + x, ⟨r • z, ?_, add_comm ..⟩, rfl⟩
    rw [openCubeSet_originCube_eq_smul_originCube_zero]
    exact Set.smul_mem_smul_set hz
  have hqm : QuasiMeasurePreserving φ (volume.restrict V) (volume.restrict U) := by
    apply QuasiMeasurePreserving.restrict _ hmaps
    have h := (measurePreserving_matVecMul_orthogonal hR).quasiMeasurePreserving.comp
      ((measurePreserving_add_right volume x).quasiMeasurePreserving.comp
        (quasiMeasurePreserving_smul volume hr.ne'))
    exact (funext hφ).symm ▸ h
  have hf : f = fun z ↦ B (K (φ z) - H) := by
    funext z
    rw [hφ]
    rfl
  have hφd (z : Vec d) : HasFDerivAt φ P z := P.hasFDerivAt.add_const (A x)
  have hdiff (z : Vec d) (hz : z ∈ V) :
      fderiv ℝ f z = L (fderiv ℝ K (φ z)) := by
    rw [hf]
    exact (B.hasFDerivAt.comp z
      (((hK.2.1 (φ z) (hmaps hz)).hasFDerivAt.comp z (hφd z)).sub_const H)).fderiv
  have hdiff₂ : ∀ᵐ y ∂volume.restrict U, DifferentiableAt ℝ (fderiv ℝ K) y := by
    obtain ⟨N, hN⟩ := hK.2.2
    let : FiniteDimensional ℝ (Mat d) := by
      change FiniteDimensional ℝ (Fin d → Fin d → ℝ)
      infer_instance
    have hfd : FiniteDimensional ℝ (Vec d →L[ℝ] Mat d) :=
      ContinuousLinearMap.finiteDimensional
    filter_upwards [@LipschitzOnWith.ae_differentiableWithinAt (Vec d) _ _ _ _
      (Vec d →L[ℝ] Mat d) _ _ N U volume _ hfd _ (fderiv ℝ K) hN hU.measurableSet,
      ae_restrict_mem hU.measurableSet] with z hz hzU
    exact hz.differentiableAt (hU.mem_nhds hzU)
  have hV : IsOpen V := isOpen_openCubeSet _
  have hL (J : Vec d →L[ℝ] Mat d) :
      matrixDerivativeNorm (L J) ≤ r * matrixDerivativeNorm J := by
    refine csSup_le (matrixDerivativeNorm_range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩
    have hv : vecNorm (A v.1) ≤ 1 := (vecNorm_matVecMul_orthogonal hR _).trans_le v.2
    have he : L J v.1 = r • B (J (A v.1)) := by
      change B (J (r • A v.1)) = _
      rw [map_smul, map_smul]
    change matrixNorm (L J v.1) ≤ _
    rw [he, matrixNorm_smul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left ((perturb_matrixNorm_rotate_le hR _).trans
      (matrixNorm_apply_le_matrixDerivativeNorm J _ hv)) hr.le
  constructor
  · filter_upwards [hqm.ae hD, ae_restrict_mem hV.measurableSet] with z hz hzV
    rw [hdiff z hzV]
    exact (hL _).trans (mul_le_mul_of_nonneg_left hz hr.le)
  · filter_upwards [hqm.ae hT, hqm.ae hdiff₂, ae_restrict_mem hV.measurableSet] with z hz hz' hzV
    have hh : HasFDerivAt (fderiv ℝ f)
        (L.comp ((fderiv ℝ (fderiv ℝ K) (φ z)).comp P)) z := by
      refine (L.hasFDerivAt.comp z (hz'.hasFDerivAt.comp z (hφd z))).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds hzV] with y hy
      exact hdiff y hy
    have he := @HasFDerivAt.fderiv ℝ _ (Vec d) _ _ _ (Vec d →L[ℝ] Mat d) _ _ _
      _ _ _ _ _ _ (ContinuousLinearMap.continuousSMul) _ hh
    change matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ f) z) ≤ r ^ 2 * T
    refine (congrArg matrixSecondDerivativeNorm he).le.trans ?_
    refine csSup_le (matrixSecondDerivativeNorm_range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩
    have hv : vecNorm (A v.1) ≤ 1 := (vecNorm_matVecMul_orthogonal hR _).trans_le v.2
    let J := fderiv ℝ (fderiv ℝ K) (φ z)
    change matrixDerivativeNorm (L (J (r • A v.1))) ≤ r ^ 2 * T
    rw [map_smul, map_smul]
    refine csSup_le (matrixDerivativeNorm_range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    change matrixNorm ((r • L (J (A v.1))) w.1) ≤ _
    rw [_root_.smul_apply, matrixNorm_smul, abs_of_pos hr]
    calc
      _ ≤ r * matrixDerivativeNorm (L (J (A v.1))) :=
        mul_le_mul_of_nonneg_left (matrixNorm_apply_le_matrixDerivativeNorm _ _ w.2) hr.le
      _ ≤ r * (r * matrixDerivativeNorm (J (A v.1))) :=
        mul_le_mul_of_nonneg_left (hL _) hr.le
      _ ≤ r * (r * T) := by
        gcongr
        exact (matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm J _ hv).trans hz
      _ = _ := by ring

end AnomalousScaling
