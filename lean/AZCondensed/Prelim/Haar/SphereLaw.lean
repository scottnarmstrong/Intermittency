module

public import AZCondensed.Frozen.Defs.haarO
public import AZCondensed.Frozen.Defs.kappa
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Haar orbits and the uniform sphere measure

Adapted from `AnomalousScaling/Prelim/Shared/OrthogonalReflection.lean`,
`AnomalousScaling/Prelim/Pullback/Cells.lean` and `AnomalousScaling/Prelim/Pullback/Haar.lean`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Matrix
open scoped ENNReal Pointwise

namespace AZCondensed

variable {d : ℕ}

/-- The Haar measure on the compact orthogonal group has mass one. -/
theorem isProbabilityMeasure_haarO : IsProbabilityMeasure (haarO d) :=
  ⟨Measure.haarMeasure_self⟩

private theorem haarO_rightInvariant : (haarO d).IsMulRightInvariant := by
  let : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Matrix.orthogonalGroup (Fin d) ℝ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let := isProbabilityMeasure_haarO (d := d)
  let : (haarO d).IsMulLeftInvariant := by unfold haarO; infer_instance
  constructor
  intro R
  let ν := (haarO d).map (· * R)
  have hν : ν = haarO d := by
    exact ((Measure.haarMeasure_eq_iff ⊤ ν).mpr measure_univ).symm
  exact hν

private theorem exists_rotation_between {n : Type*} [Fintype n] [DecidableEq n]
    (x w : n → ℝ) (h : x ⬝ᵥ x = w ⬝ᵥ w) :
    ∃ R : Matrix.orthogonalGroup n ℝ, R.1 *ᵥ x = w := by
  set v := x - w with hv
  set c : ℝ := 2 / (v ⬝ᵥ v) with hc
  set H : Matrix n n ℝ := 1 - c • vecMulVec v v with hH
  have hcc : c * c * (v ⬝ᵥ v) = c + c := by
    rw [hc]
    rcases eq_or_ne (v ⬝ᵥ v) 0 with h0 | h0
    · simp [h0]
    · field_simp
      ring
  have hs : Hᵀ = H := by simp [hH, transpose_vecMulVec]
  have hm : H ∈ Matrix.orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff, hs, hH]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
    rw [smul_sub c, smul_smul, ← mul_assoc, hcc, add_smul]
    abel
  refine ⟨⟨H, hm⟩, ?_⟩
  have hvx : v ⬝ᵥ v = 2 * (v ⬝ᵥ x) := by
    simp only [hv, sub_dotProduct, dotProduct_sub, dotProduct_comm w x, ← h]
    ring
  change H *ᵥ x = w
  rw [hH, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rcases eq_or_ne (v ⬝ᵥ v) 0 with h0 | h0
  · have : x = w := sub_eq_zero.1 (hv ▸ dotProduct_self_eq_zero.1 h0)
    simp [hc, h0, this]
  · have h1 : c * (v ⬝ᵥ x) = 1 := by
      have : v ⬝ᵥ x ≠ 0 := fun h' => h0 (by rw [hvx, h', mul_zero])
      rw [hc, hvx]
      field_simp
    rw [h1, one_smul, hv, sub_sub_cancel]

private theorem rotation_norm (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    vecNorm (R.1 *ᵥ x) = vecNorm x := by
  apply (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp
  rw [vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq]
  change (R.1 *ᵥ x) ⬝ᵥ (R.1 *ᵥ x) = x ⬝ᵥ x
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    (mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2, one_mulVec]

/-- Equality of the cone measures of two sphere sets related by an isometry. -/
private theorem toSphere_congr_isometry
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {s t : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ((↑) '' t : Set (EuclideanSpace ℝ (Fin d))) = g '' ((↑) '' s)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere t =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere s := by
  rw [Measure.toSphere_apply' _ ht, Measure.toSphere_apply' _ hs, h]
  have : Set.Ioo (0 : ℝ) 1 • (g '' ((↑) '' s : Set (EuclideanSpace ℝ (Fin d)))) =
      g '' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x; constructor
    · rintro ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨a • y, ⟨a, ha, y, hy, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨a, ha, y, hy, rfl⟩, rfl⟩
      exact ⟨a, ha, g y, ⟨y, hy, rfl⟩, by simp⟩
  rw [this]
  congr 1
  rw [← g.measurePreserving.measure_preimage_equiv (f := g.toMeasurableEquiv)]
  congr 1
  exact Set.preimage_image_eq _ g.injective

/-- A rotation induces a measure-preserving map of the unit sphere. -/
private theorem exists_sphere_rotation (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    ∃ G : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      MeasurePreserving G (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ∧
      ∀ θ, (G θ).1.ofLp = R.1 *ᵥ θ.1.ofLp := by
  let L : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ⟨Matrix.toEuclideanLin R.1, fun x => rotation_norm R x.ofLp⟩
  let g := LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective)
  let G : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun θ => ⟨g θ.1, by
      have h := θ.2
      simp only [mem_sphere_zero_iff_norm] at h ⊢
      rw [g.norm_map, h]⟩
  have hG : Continuous G := (g.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨G, ⟨hG.measurable, ?_⟩, fun _ => rfl⟩
  ext t ht
  rw [Measure.map_apply hG.measurable ht]
  refine (toSphere_congr_isometry g (hG.measurable ht) ht ?_).symm
  ext x; constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hn : ‖g.symm θ.1‖ = 1 := by rw [g.symm.norm_map]; simp
    refine ⟨g.symm θ.1, ⟨⟨g.symm θ.1, by simp [hn]⟩, ?_, rfl⟩, by simp⟩
    change (⟨g (g.symm θ.1), _⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈ t
    convert hθ using 1
    exact Subtype.ext (by simp)
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨G θ, hθ, rfl⟩

/-- Equation (3.30) (sphere law).
The Haar orbit of a vector has the normalized sphere law scaled by its Euclidean length,
including the point mass at zero for the zero vector. -/
theorem map_haarO_eq_sphere (hd : 2 ≤ d) (x : Vec d) :
    (haarO d).map (fun R => R.1 *ᵥ x) =
      let τ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
      ((τ Set.univ)⁻¹ • τ).map (fun θ => vecNorm x • θ.1.ofLp) := by
  let : NeZero d := ⟨by omega⟩
  let := isProbabilityMeasure_haarO (d := d)
  let := haarO_rightInvariant (d := d)
  let τ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let : NeZero τ := ⟨Measure.toSphere_ne_zero _⟩
  let σ := (τ Set.univ)⁻¹ • τ
  let : IsProbabilityMeasure σ := inferInstance
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Vec d :=
    fun θ => vecNorm x • θ.1.ofLp
  have hφ : Continuous φ := by fun_prop
  change (haarO d).map (fun R => R.1 *ᵥ x) = σ.map φ
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), lintegral_map hf hφ.measurable]
  have horbit (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ∫⁻ R, f (R.1 *ᵥ φ θ) ∂haarO d = ∫⁻ R, f (R.1 *ᵥ x) ∂haarO d := by
    have hn : vecNorm (φ θ) = vecNorm x := by
      change ‖WithLp.toLp 2 (vecNorm x • θ.1.ofLp)‖ = vecNorm x
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (vecNorm_nonneg _)]
      have hθ : ‖θ.1‖ = 1 := by simp
      rw [hθ, mul_one]
    obtain ⟨S, hS⟩ := exists_rotation_between x (φ θ) (by
      change vecNormSq x = vecNormSq (φ θ)
      rw [← vecNorm_sq_eq_vecNormSq, ← vecNorm_sq_eq_vecNormSq, hn])
    rw [← lintegral_mul_right_eq_self (μ := haarO d) (fun R => f (R.1 *ᵥ x)) S]
    simp only [Submonoid.coe_mul, ← mulVec_mulVec, hS]
  have hinv (R : Matrix.orthogonalGroup (Fin d) ℝ) :
      ∫⁻ θ, f (R.1 *ᵥ φ θ) ∂σ = ∫⁻ θ, f (φ θ) ∂σ := by
    obtain ⟨G, hG, hGR⟩ := exists_sphere_rotation R
    have hGσ : σ.map G = σ := by
      rw [show σ = (τ Set.univ)⁻¹ • τ from rfl, Measure.map_smul, hG.map_eq]
      exact hG.measurable.aemeasurable
    calc
      _ = ∫⁻ θ, (f ∘ φ) (G θ) ∂σ := by
        apply lintegral_congr
        intro θ
        change f (R.1 *ᵥ (vecNorm x • θ.1.ofLp)) =
          f (vecNorm x • (G θ).1.ofLp)
        rw [hGR, mulVec_smul]
      _ = _ := by
        rw [← lintegral_map (hf.comp hφ.measurable) hG.measurable, hGσ]
        rfl
  have hm : Measurable (Function.uncurry (fun
      (R : Matrix.orthogonalGroup (Fin d) ℝ)
      (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =>
      f (R.1 *ᵥ φ θ))) := hf.comp (by fun_prop)
  calc
    _ = ∫⁻ θ, ∫⁻ R, f (R.1 *ᵥ φ θ) ∂haarO d ∂σ := by simp [horbit]
    _ = ∫⁻ R, ∫⁻ θ, f (R.1 *ᵥ φ θ) ∂σ ∂haarO d :=
      (lintegral_lintegral_swap hm.aemeasurable).symm
    _ = _ := by simp [hinv]

private theorem firstCoordVec_norm (hd : 2 ≤ d) : vecNorm (firstCoordVec d) = 1 := by
  let : NeZero d := ⟨by omega⟩
  have h : firstCoordVec d = Pi.single (0 : Fin d) 1 := by
    funext i
    simp only [firstCoordVec, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
  rw [vecNorm, h, PiLp.toLp_single, PiLp.norm_single, norm_one]

/-- The first-coordinate moment of Haar probability is the sphere moment
defined in Definition 3.1. -/
theorem integral_haarO_firstCoord_eq_kappa (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    (∫ R, |vecDot (matVecMul R.1 (firstCoordVec d)) (firstCoordVec d)| ^ p ∂haarO d) =
      kappa d p := by
  have hf : Continuous (fun x : Vec d => |vecDot x (firstCoordVec d)| ^ p) := by
    change Continuous (fun x : Vec d => |x ⬝ᵥ firstCoordVec d| ^ p)
    exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)
  calc
    _ = ∫ x, |vecDot x (firstCoordVec d)| ^ p
        ∂(haarO d).map (fun R => R.1 *ᵥ firstCoordVec d) :=
      (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [map_haarO_eq_sphere hd, integral_map (by fun_prop) hf.aestronglyMeasurable]
      simp only [firstCoordVec_norm hd, one_smul]
      rfl

/-- Equation (3.30) (positive). The spherical moment is strictly positive and bounded above by one. -/
theorem kappa_pos_le_one (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    0 < kappa d p ∧ kappa d p ≤ 1 := by
  rw [← integral_haarO_firstCoord_eq_kappa hd hp]
  let := isProbabilityMeasure_haarO (d := d)
  let : (haarO d).IsHaarMeasure := by unfold haarO; infer_instance
  have hp0 : 0 ≤ p := by linarith
  have hc : Continuous (fun R : Matrix.orthogonalGroup (Fin d) ℝ =>
      |vecDot (matVecMul R.1 (firstCoordVec d)) (firstCoordVec d)| ^ p) := by
    change Continuous (fun R : Matrix.orthogonalGroup (Fin d) ℝ =>
      |(R.1 *ᵥ firstCoordVec d) ⬝ᵥ firstCoordVec d| ^ p)
    exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp0
  have hs : vecDot (firstCoordVec d) (firstCoordVec d) = 1 := by
    change vecNormSq (firstCoordVec d) = 1
    rw [← vecNorm_sq_eq_vecNormSq, firstCoordVec_norm hd, one_pow]
  constructor
  · refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (x := 1) ?_
    change |vecDot ((1 : Mat d) *ᵥ firstCoordVec d) (firstCoordVec d)| ^ p ≠ 0
    rw [one_mulVec, hs, abs_one, Real.one_rpow]
    exact one_ne_zero
  · calc
      _ ≤ ∫ _ : Matrix.orthogonalGroup (Fin d) ℝ, (1 : ℝ) ∂haarO d := by
        refine integral_mono (hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun R => ?_
        apply Real.rpow_le_one (abs_nonneg _) _ hp0
        change |vecDot (R.1 *ᵥ firstCoordVec d) (firstCoordVec d)| ≤ 1
        simpa only [rotation_norm, firstCoordVec_norm hd, one_mul] using
          abs_vecDot_le_vecNorm_mul_vecNorm (R.1 *ᵥ firstCoordVec d) (firstCoordVec d)
      _ = 1 := by simp

end AZCondensed
