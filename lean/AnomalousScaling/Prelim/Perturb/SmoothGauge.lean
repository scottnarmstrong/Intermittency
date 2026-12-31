module

public import AnomalousScaling.Prelim.Defs.Weighted
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.GradientW1Infinity
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.W1Infinity
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.ValueL2
import AnomalousScaling.Prelim.Perturb.PullSize
import AnomalousScaling.Prelim.Perturb.SkewPullback
import AnomalousScaling.Prelim.Perturb.UnitSkew
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Discharge.UnitCubeValue
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Homogenization.Geometry.TriadicCubeTranslation

/-!
# Quantitative unit-cube gauges for smooth perturbations

The essential bounds for the field and the two derivative tensors give all
three unit-cube norms used in the response estimates of ABK26.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_toReal_eLpNorm_top_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ M) :
    (eLpNorm f ∞ μ).toReal ≤ M := by
  by_cases hm : AEStronglyMeasurable f μ
  · rw [eLpNorm_exponent_top hm]
    exact ENNReal.toReal_le_of_le_ofReal hM (eLpNormEssSup_le_of_ae_bound
      (h.mono fun _ hx ↦ (Real.norm_of_nonneg hx.1).trans_le hx.2))
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, ENNReal.toReal_top]
    exact hM

/-- The pullback carries the two rescaled derivative bounds and the original
value bound. -/
theorem exists_perturb_unit_gauges {U : Set (Vec d)} (hU : IsOpen U)
    {K : Vec d → Mat d} (hK : IsSkewW2Infty U K)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {k : ℤ} (hsub : rotCube R x k ⊆ U) {H : Mat d}
    (hH : matTranspose H = -H) {D T M : ℝ} (hD₀ : 0 ≤ D) (hT₀ : 0 ≤ T) (hM₀ : 0 ≤ M)
    (hD : ∀ᵐ y ∂volume.restrict U, matrixDerivativeNorm (fderiv ℝ K y) ≤ D)
    (hT : ∀ᵐ y ∂volume.restrict U, matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) y) ≤ T)
    (hM : ∀ y ∈ rotCube R x k, matrixNorm (K y - H) ≤ M) :
    ∃ h : UnitCubeSkewW2Infinity d,
      h.toLInfSkewMatrixFieldOn.1.1 =
        (fun z ↦ rigidPull R x (fun y ↦ K y - H) ((3 : ℝ) ^ k • z)) ∧
      h.gradientW1Infinity ≤ max (((3 : ℝ) ^ k) ^ 2 * T) ((3 : ℝ) ^ k * D) ∧
      h.w1Infinity ≤ max ((3 : ℝ) ^ k * D) M ∧ h.valueL2 ≤ M := by
  let V := openCubeSet (originCube d 0)
  let r : ℝ := (3 : ℝ) ^ k
  let f := fun z ↦ rigidPull R x (fun y ↦ K y - H) (r • z)
  obtain ⟨h, hf, hd, ht⟩ := exists_unitCubeSkewW2Infinity (hK.unitPull R x k hsub hH)
  obtain ⟨h₁, h₂⟩ := perturb_pull_derivatives_le hU hK hR hsub H hD hT
  have h₀ : ∀ᵐ z ∂volume.restrict V, matrixNorm (f z) ≤ M := by
    filter_upwards [ae_restrict_mem (isOpen_openCubeSet (originCube d 0)).measurableSet] with z hz
    have hz' : matVecMul R (r • z + x) ∈ rotCube R x k := by
      refine ⟨r • z + x, ⟨r • z, ?_, add_comm ..⟩, rfl⟩
      rw [openCubeSet_originCube_eq_smul_originCube_zero]
      exact Set.smul_mem_smul_set hz
    exact (perturb_matrixNorm_rotate_le hR _).trans (hM _ hz')
  have hD' : (eLpNorm (fun z ↦ matrixDerivativeNorm (h.firstDeriv z)) ∞
      (volume.restrict V)).toReal ≤ r * D := by
    rw [hd]
    exact perturb_toReal_eLpNorm_top_le (by positivity)
      (h₁.mono fun _ hz ↦ ⟨matrixDerivativeNorm_nonneg _, hz⟩)
  have hT' : (eLpNorm (fun z ↦ matrixSecondDerivativeNorm (h.secondDeriv z)) ∞
      (volume.restrict V)).toReal ≤ r ^ 2 * T := by
    rw [ht]
    exact perturb_toReal_eLpNorm_top_le (by positivity)
      (h₂.mono fun _ hz ↦ ⟨matrixSecondDerivativeNorm_nonneg _, hz⟩)
  have hM' : (eLpNorm (fun z ↦ matrixNorm (f z)) ∞ (volume.restrict V)).toReal ≤ M :=
    perturb_toReal_eLpNorm_top_le hM₀ (h₀.mono fun _ hz ↦ ⟨matrixNorm_nonneg _, hz⟩)
  refine ⟨h, hf, max_le_max hT' hD', ?_, ?_⟩
  · have hh : h.w1Infinity =
        max (eLpNorm (fun z ↦ matrixDerivativeNorm (h.firstDeriv z)) ∞ (volume.restrict V)).toReal
          (eLpNorm (fun z ↦ matrixNorm (f z)) ∞ (volume.restrict V)).toReal := by
      unfold UnitCubeSkewW2Infinity.w1Infinity
      rw [hf]
      rfl
    exact hh.le.trans (max_le_max hD' hM')
  · change (eLpNorm (fun z ↦ matrixNorm (h.toLInfSkewMatrixFieldOn.1.1 z)) 2
      (volume.restrict V)).toReal ≤ M
    have hme : AEStronglyMeasurable (fun z ↦ matrixNorm (h.toLInfSkewMatrixFieldOn.1.1 z))
        (volume.restrict V) :=
      Algsuperdiff.Section24.UnitCubeSkewW2Infinity.continuous_matrixNorm.comp_aestronglyMeasurable
        (Algsuperdiff.Section24.UnitCubeSkewW2Infinity.aestronglyMeasurable_of_entries
          fun i j ↦ (h.toLInfSkewMatrixFieldOn.1.2 i j).aestronglyMeasurable)
    refine ENNReal.toReal_le_of_le_ofReal hM₀ ?_
    have hb := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hme (C := M) (by
      rw [hf]
      exact h₀.mono fun z hz ↦ by rwa [Real.norm_of_nonneg (matrixNorm_nonneg _)])
    have hv : volume.restrict V Set.univ = 1 := by
      rw [Measure.restrict_apply_univ]
      exact volume_openCubeSet_originCube_zero _
    simpa only [hv, ENNReal.one_rpow, one_mul] using hb

end AnomalousScaling
