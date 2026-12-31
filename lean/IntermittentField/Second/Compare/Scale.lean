module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Prelim.Perturb.UnitTransport
public import AnomalousScaling.Fresh.Inner.Dilation
import IntermittentField.Inviscid.Scaling.Average
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Scale invariance of the homogenization error (e.second.error)

`sections/10-second.tex:20`: the error `ℰ_s(D; A, 1)` of the field `A(x) = σ⁻¹ a(3^m x)` on the unit cube
equals `ℰ_s(□_m; a, σ)` (dilation of the cube and the field, multiplication of the field and of `σ` by one
constant).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling
open scoped Pointwise

variable {d : ℕ}

/-- The dilated and rescaled field `σ⁻¹ a(3^m ·)` is uniformly elliptic on the unit cube `D` when
`a` is uniformly elliptic on `□_m`. -/
theorem socomp_isUniformlyElliptic_scale {m : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube (0 : Vec d) m) a) {σ : ℝ} (hσ : 0 < σ) :
    IsUniformlyElliptic (cube (0 : Vec d) 0)
      (fun x ↦ σ⁻¹ • a ((3 : ℝ) ^ m • x)) := by
  have hr : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hV : cube (0 : Vec d) m = (3 : ℝ) ^ m • cube (0 : Vec d) 0 := by
    simpa only [zero_add] using Fresh.zero_cube_dilation (d := d) 0 m
  have hq := ivscale_quasiMeasurePreserving hr (cube (0 : Vec d) 0)
  rw [← hV] at hq
  obtain ⟨hmem, lam, hlam, hco⟩ := ha
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    isFiniteMeasure_restrict.2 (by
      rw [cube, zero_vadd]; exact (isBounded_openCubeSet _).measure_lt_top.ne)
  refine ⟨fun i j ↦ ?_, lam * σ⁻¹, by positivity, ?_⟩
  · have h1 := enorm_ae_le_eLpNormEssSup (fun x ↦ a x i j) (volume.restrict (cube (0 : Vec d) m))
    have hfin : eLpNormEssSup (fun x ↦ a x i j) (volume.restrict (cube (0 : Vec d) m)) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (hmem i j).aestronglyMeasurable]
      exact (hmem i j).eLpNorm_ne_top
    refine MemLp.of_bound
      (((hmem i j).aestronglyMeasurable.comp_quasiMeasurePreserving hq).const_smul σ⁻¹)
      ((eLpNormEssSup (fun x ↦ a x i j) (volume.restrict (cube (0 : Vec d) m))).toReal * |σ⁻¹|) ?_
    · filter_upwards [hq.ae h1] with x hx
      have := ENNReal.toReal_mono hfin hx
      simp only [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm] at this
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  · filter_upwards [hq.ae hco] with x hx ζ
    have h := hx ζ
    change lam * σ⁻¹ * vecNormSq ζ ≤ dotProduct ζ ((σ⁻¹ • a ((3 : ℝ) ^ m • x)).mulVec ζ)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm lam, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 hσ.le)

/-- Dilation of the cube and the field: `ℰ_s(D; a(3^m ·), σ) = ℰ_s(□_m; a, σ)`. -/
private theorem socomp_error_dilate [NeZero d] {m : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube (0 : Vec d) m) a) {s : ℝ} (σ : ℝ) :
    homogErrorS s 1 0 0 (fun x ↦ a ((3 : ℝ) ^ m • x)) σ = homogErrorS s 1 0 m a σ := by
  have ha' : IsUniformlyElliptic (cube (0 : Vec d) 0) (fun x ↦ a ((3 : ℝ) ^ m • x)) := by
    simpa using socomp_isUniformlyElliptic_scale ha one_pos
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  obtain ⟨b₁, hb₁, -, -, hE₁⟩ := exists_unitCube_coeffOn_rotCube h1 (x := 0) (l := m)
    (by rwa [compare_rotCube_one])
  obtain ⟨b₂, hb₂, -, -, hE₂⟩ := exists_unitCube_coeffOn_rotCube h1 (x := 0) (l := 0)
    (by rwa [compare_rotCube_one])
  have hrp : ∀ b : CoeffField d, rigidPull (1 : Mat d) 0 b = b := fun b ↦ funext fun x ↦ by
    have h : matVecMul (1 : Mat d) (x + 0) = x := by
      rw [add_zero]; exact Matrix.one_mulVec x
    change matTranspose (1 : Mat d) * b (matVecMul 1 (x + 0)) * 1 = b x
    rw [h, mul_one, matTranspose, Matrix.transpose_one, one_mul]
  simp only [hrp, zpow_zero, one_smul] at hb₁ hb₂
  obtain ⟨F, hF⟩ := exists_isFamilyOn_coeffOn b₁
  have hF₁ : Homogenization.Book.Ch02.CoeffOn.AEEq (F.coeffOn (originCube d 0)) b₁ := hF
  have hF₂ : Homogenization.Book.Ch02.CoeffOn.AEEq (F.coeffOn (originCube d 0)) b₂ := hF₁.trans (hb₁.trans hb₂.symm)
  have hchar : ∀ (b : Homogenization.Book.Ch02.CoeffOn (Homogenization.Book.Ch02.cubeDomain (originCube d 0)))
      (a0 : Mat d), Homogenization.Book.Ch02.CoeffOn.AEEq (F.coeffOn (originCube d 0)) b →
      Algsuperdiff.Frozen.Section24.unitCubeHomogenizationError s .infinity (.finite 2) b a0 =
        Homogenization.Book.Ch02.HomogenizationErrorOnCube (originCube d 0) s .infinity (.finite 2) F a0 :=
    fun b a0 hb ↦ (Classical.choose_spec
      (Algsuperdiff.Frozen.Section24.existsUnique_unitCubeHomogenizationError s .infinity (.finite 2)
        b a0)).1 F hb
  unfold homogErrorS
  rw [hE₂, hE₁, hchar _ _ hF₁, hchar _ _ hF₂]

/-- Multiplying the field by `σ⁻¹` and `σ` by `σ⁻¹ · σ`: `𝔍(U; σ⁻¹ a, 1) = 𝔍(U; a, σ)`. -/
private theorem socomp_coarseJ_smul {σ : ℝ} (hσ : 0 < σ) (U : Set (Vec d)) (a : CoeffField d) :
    coarseJ U (σ⁻¹ • a) 1 = coarseJ U a σ := by
  have hadj : adjointCoeffField (σ⁻¹ • a) = σ⁻¹ • adjointCoeffField a :=
    funext fun x ↦ Matrix.transpose_smul σ⁻¹ (a x)
  have hsq : Real.sqrt σ⁻¹ = (Real.sqrt σ)⁻¹ := Real.sqrt_inv σ
  have key : ∀ (b : CoeffField d) (e : Vec d),
      ResponseJ U ((Real.sqrt 1)⁻¹ • e) (Real.sqrt 1 • e) (σ⁻¹ • b) =
        ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) b := fun b e ↦ by
    rw [responseJ_homogeneous_coeffField U _ _ b (inv_pos.2 hσ), hsq, inv_inv, Real.sqrt_one,
      inv_one, one_smul]
  simp only [coarseJ, coarseJValueSet, hadj, key]

/-- **(e.second.error).** For `a` uniformly elliptic on `□_m`, `σ > 0` and `A(x) = σ⁻¹ a(3^m x)`,
`ℰ_s(D; A, 1) = ℰ_s(□_m; a, σ)` for every index `s > 0`. -/
theorem socomp_error_scale [NeZero d] {m : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube (0 : Vec d) m) a) {σ : ℝ} (hσ : 0 < σ) {s : ℝ} (hs : 0 < s) :
    homogErrorS s 1 0 0 (fun x ↦ σ⁻¹ • a ((3 : ℝ) ^ m • x)) 1 = homogErrorS s 1 0 m a σ := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have ha1 := socomp_isUniformlyElliptic_scale ha one_pos
  simp only [inv_one, one_smul] at ha1
  have ha2 := socomp_isUniformlyElliptic_scale ha hσ
  rw [← socomp_error_dilate ha σ,
    show (fun x ↦ σ⁻¹ • a ((3 : ℝ) ^ m • x)) = σ⁻¹ • fun x ↦ a ((3 : ℝ) ^ m • x) from rfl]
  rw [homogErrorS_eq_familyError h1 (by rwa [compare_rotCube_one]) hs hσ,
    homogErrorS_eq_familyError h1 (by rwa [compare_rotCube_one]) hs one_pos]
  unfold familyError
  simp only [socomp_coarseJ_smul hσ]

end IntermittentField
