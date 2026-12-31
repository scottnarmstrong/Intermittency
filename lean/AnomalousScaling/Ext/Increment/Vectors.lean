module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.incrementStructure
import AnomalousScaling.Ext.Increment.Continuity
import AnomalousScaling.Ext.Increment.Measurable
import AnomalousScaling.Ext.Increment.RigidMotion
import AnomalousScaling.Ext.Increment.ShiftAverage
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Shared.OrthogonalHaar
import AnomalousScaling.TwoLevel.Dipole.Representer

/-!
# The increment vector formula

AZ, Lemma 14.14, lines 126–136. The rotated spatial kernel is pulled back on each fibre. Haar integration
averages the slope direction, and the affine change of variables in each triadic cell identifies the resulting
spatial average with the shift integral.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem increment_inner_add_mem {l : ℤ} {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ (3 : ℝ) ^ (l - 2)) {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) :
    Set.MapsTo (fun x ↦ x + s • e') (cube (0 : Vec d) (l - 2)) (cube 0 l) := by
  intro x hx
  simp only [cube, TwoLevel.azDipole_cube_eq_ball, mem_ball_zero_iff] at hx ⊢
  have he : ‖s • e'‖ ≤ (3 : ℝ) ^ (l - 2) := by
    rw [norm_smul, Real.norm_of_nonneg hs₀]
    exact (mul_le_mul_of_nonneg_left ((norm_le_vecNorm e').trans_eq he') hs₀).trans
      (by simpa only [mul_one] using hs)
  have hl : (3 : ℝ) ^ l = 3 ^ (l - 2) * 9 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), sub_add_cancel]
  exact (norm_add_le _ _).trans_lt (by linarith only [hx, he, hl, zpow_pos (three_pos : (0 : ℝ) < 3) (l - 2)])

private theorem increment_laverage_rotated [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (l : ℤ) (ω : ℤ → ShellField d) (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (e : Vec d) {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (3 : ℝ) ^ (l - 2)) (p : ℝ)
    (v : Fin d → Vec d → ℝ)
    (hv : ∀ i, v i =ᵐ[volume.restrict (cube (0 : Vec d) l)]
      TwoLevel.solutionFun (cube (0 : Vec d) l) (cube_isDomain 0 l)
        (coeffField ν l (envPull R.1 0 ω))
        (coeffField_isUniformlyElliptic hν l (envPull R.1 0 ω) (cube_isDomain 0 l).2.1)
        (Pi.single i 1) 0) :
    let u := TwoLevel.solutionFun (rotCube R.1 0 l) (rotCube_isDomain R.2 0 l)
      (coeffField ν l ω) (coeffField_isUniformlyElliptic hν l ω (rotCube_isDomain R.2 0 l).2.1)
      e 0
    (⨍⁻ x in rotCube R.1 0 (l - 2), ENNReal.ofReal (|u (x + r • matVecMul R.1 e') - u x| ^ p)
      ∂volume) =
    ⨍⁻ x in cube (0 : Vec d) (l - 2),
      ENNReal.ofReal (|vecDot (fun i ↦ v i (x + r • e') - v i x)
        (matVecMul (matTranspose R.1) e)| ^ p) ∂volume := by
  intro u
  let S := cube (0 : Vec d) (l - 2)
  let V := cube (0 : Vec d) l
  let T : Vec d → Vec d := matVecMul R.1
  let S' := rotCube R.1 (0 : Vec d) (l - 2)
  let ξ := matVecMul (matTranspose R.1) e
  have hpre : S = (fun x ↦ matVecMul R.1 (x + 0)) ⁻¹' S' :=
    cube_zero_eq_preimage_rotCube R.2 0 (l - 2)
  have hmp : MeasurePreserving T (volume.restrict S) (volume.restrict S') := by
    simpa only [add_zero] using measurePreserving_cubeMotion R.2 0 hpre
  let E : Vec d ≃ₜ Vec d :=
    Homeomorph.mk ⟨T, matVecMul (matTranspose R.1), matVecMul_transpose_matVecMul R.2,
      matVecMul_matVecMul_transpose R.2⟩
      (Matrix.mulVecLin R.1).continuous_of_finiteDimensional
      (Matrix.mulVecLin (matTranspose R.1)).continuous_of_finiteDimensional
  have hvol : volume S = volume S' := by
    have h := hmp.measure_preimage_emb E.measurableEmbedding Set.univ
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using h
  have heq₀ := increment_solutionFun_ae_pullback R.2 0 l
    (isOpenBoundedConvexDomain_rotCube R.2 0 l) (rotCube_isDomain R.2 0 l)
    (cube_zero_eq_preimage_rotCube R.2 0 l) hν ω e
  have ha := coeffField_isUniformlyElliptic hν l (envPull R.1 0 ω) (cube_isDomain 0 l).2.1
  have heq₁ := solutionFun_ae_sum_single (cube_isDomain 0 l) ha ξ
  have heq : (fun x ↦ u (T x)) =ᵐ[volume.restrict V] fun x ↦ ∑ i, ξ i * v i x := by
    filter_upwards [heq₀, heq₁, ae_all_iff.2 hv] with x hx hx' hxi
    have hzero : matVecMul R.1 0 = 0 := Matrix.mulVec_zero _
    have hdot : vecDot e 0 = 0 := dotProduct_zero _
    simp only [add_zero, hzero, hdot] at hx
    refine hx.trans (hx'.trans ?_)
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (ξ i * ·) (hxi i).symm
  have hS : S ⊆ V := cube_sub_two_subset _ _
  have hmove : S ⊆ (fun x ↦ x + r • e') ⁻¹' V := increment_inner_add_mem hr hr' he'
  have hmp' := (measurePreserving_add_right volume (r • e')).restrict_preimage
    (measurableSet_cube (0 : Vec d) l)
  have heq' : ∀ᵐ x ∂volume.restrict S,
      u (T (x + r • e')) = ∑ i, ξ i * v i (x + r • e') :=
    ae_restrict_of_ae_restrict_of_subset hmove
      (hmp'.quasiMeasurePreserving.ae heq)
  rw [setLAverage_eq, setLAverage_eq, ← hvol, ← hmp.lintegral_comp_emb E.measurableEmbedding]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [heq', ae_restrict_of_ae_restrict_of_subset hS heq] with x hx hx'
  have hlin : T (x + r • e') = T x + r • T e' := by
    exact (Matrix.mulVecLin R.1).map_add x (r • e') |>.trans
      (congrArg (T x + ·) ((Matrix.mulVecLin R.1).map_smul r e'))
  rw [← hlin, hx, hx']
  congr 3
  rw [← Finset.sum_sub_distrib]
  change _ = ∑ i, (v i (x + r • e') - v i x) * ξ i
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem increment_laverage_rotated_div [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (l : ℤ) (ω : ℤ → ShellField d) (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (e : Vec d) {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ (3 : ℝ) ^ (l - 2)) (p : ℝ)
    (v : Fin d → Vec d → ℝ)
    (hv : ∀ i, v i =ᵐ[volume.restrict (cube (0 : Vec d) l)]
      TwoLevel.solutionFun (cube (0 : Vec d) l) (cube_isDomain 0 l)
        (coeffField ν l (envPull R.1 0 ω))
        (coeffField_isUniformlyElliptic hν l (envPull R.1 0 ω) (cube_isDomain 0 l).2.1)
        (Pi.single i 1) 0) :
    let u := TwoLevel.solutionFun (rotCube R.1 0 l) (rotCube_isDomain R.2 0 l)
      (coeffField ν l ω) (coeffField_isUniformlyElliptic hν l ω (rotCube_isDomain R.2 0 l).2.1)
      e 0
    let S := cube (0 : Vec d) (l - 2)
    let ξ := matVecMul (matTranspose R.1) e
    (⨍⁻ x in rotCube R.1 0 (l - 2), ENNReal.ofReal (|u (x + r • matVecMul R.1 e') - u x| ^ p)
      ∂volume) =
    ENNReal.ofReal (r ^ p) * ∫⁻ x,
      ENNReal.ofReal (|vecDot (fun i ↦ (v i (x + r • e') - v i x) / r) ξ| ^ p)
      ∂((volume S)⁻¹ • volume.restrict S) := by
  intro u S ξ
  refine (increment_laverage_rotated hν l ω R e he' hr.le hr' p v hv).trans ?_
  rw [setLAverage_eq', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  have hdot : vecDot (fun i ↦ v i (x + r • e') - v i x) ξ =
      r * vecDot (fun i ↦ (v i (x + r • e') - v i x) / r) ξ := by
    unfold vecDot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only
      field_simp
  change ENNReal.ofReal (|vecDot (fun i ↦ v i (x + r • e') - v i x) ξ| ^ p) = _
  rw [hdot,
    abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]

private theorem increment_haar_projection [NeZero d] {p : ℝ} (hp : 0 ≤ p) {e : Vec d}
    (he : Book.Ch02.vecNorm e = 1) :
    0 < kappa d p ∧ ∀ v : Vec d,
      (∫⁻ R, ENNReal.ofReal (|vecDot v (matVecMul (matTranspose R.1) e)| ^ p) ∂haarO d) =
        ENNReal.ofReal (kappa d p) * ENNReal.ofReal (Book.Ch02.vecNorm v ^ p) := by
  let := isProbabilityMeasure_haarO (d := d)
  have : (haarO d).IsHaarMeasure := by unfold haarO; infer_instance
  let f := firstCoordVec d
  have hf : f = Pi.single (0 : Fin d) 1 := by
    funext i
    simp only [f, firstCoordVec, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
  have hfn : Book.Ch02.vecNorm f = 1 := by
    rw [Book.Ch02.vecNorm, hf, PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hpos : 0 < kappa d p := by
    have hc : Continuous fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
        |vecDot (matVecMul R.1 f) f| ^ p :=
      (continuous_abs.comp ((continuous_subtype_val.matrix_mulVec continuous_const).dotProduct
        continuous_const)).rpow_const fun _ ↦ Or.inr hp
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun R ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (x := 1) ?_
    have h₁ : matVecMul (1 : Mat d) f = f := Matrix.one_mulVec f
    rw [OneMemClass.coe_one, h₁, hf]
    simp [vecDot, Pi.single_apply, firstCoordVec]
  refine ⟨hpos, fun v ↦ ?_⟩
  have h := Fresh.integral_abs_vecDot_orthogonalGroup_rpow (haarO d) hp v he hfn
  rw [← ofReal_integral_eq_lintegral_ofReal h.1
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), h.2,
    ← ENNReal.ofReal_mul hpos.le]
  rfl

private theorem measurable_increment_difference {Ω : Type*} [MeasurableSpace Ω]
    (v : Fin d → Ω → Vec d → ℝ) (hv : ∀ i, Measurable (Function.uncurry (v i)))
    (e' : Vec d) (r : ℝ) :
    Measurable (fun q : Ω × Vec d ↦ fun i ↦ (v i q.1 (q.2 + r • e') - v i q.1 q.2) / r) := by
  refine Measurable.of_eval fun i ↦ ?_
  exact (((hv i).comp (measurable_fst.prodMk (measurable_snd.add_const (r • e')))).sub
    (hv i)).div_const r

private theorem increment_cell_integrand (M : ABKModel d) [NeZero d]
    (n : ℤ) (l : {l : ℤ // n + 2 ≤ l}) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) (p : ℝ)
    (v : Fin d → (ℤ → ShellField d) → Vec d → ℝ)
    (hv : ∀ i ω, ContinuousOn (v i ω) (cube (0 : Vec d) l.1) ∧
      IntegrableOn (v i ω) (cube (0 : Vec d) l.1) ∧
      v i ω =ᵐ[volume.restrict (cube (0 : Vec d) l.1)]
        TwoLevel.solutionFun (cube (0 : Vec d) l.1) (cube_isDomain 0 l.1)
          (coeffField M.nu l.1 ω)
          (coeffField_isUniformlyElliptic M.nu_pos l.1 ω (cube_isDomain 0 l.1).2.1)
          (Pi.single i 1) 0)
    [Fintype (cellIndex d n (l.1 - 2))]
    (ϑ : cube (0 : Vec d) 0) (ω : ℤ → ShellField d) :
    let I := cellIndex d n (l.1 - 2)
    let x (y : I) := latticePt n y.1 + (3 : ℝ) ^ n • ϑ.1
    ENNReal.ofReal (cellAvg I fun y ↦ Book.Ch02.vecNorm
      (incrementVector M.nu_pos n l.1 l.2 0 y.1 (by simpa only [sub_zero] using y.2)
        ϑ r hr e' he' ω) ^ p) =
      (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ y : I,
        ENNReal.ofReal (Book.Ch02.vecNorm (fun i ↦ (v i ω (x y + r • e') - v i ω (x y)) / r) ^ p) := by
  classical
  intro I x
  have hzero : latticePt n (0 : Fin d → ℤ) = 0 := by
    ext i
    simp [latticePt]
  have hrep (i : Fin d) (ω : ℤ → ShellField d) (b : Vec d) (hb : b = 0) :
      ContinuousOn (v i ω) (cube b l.1) ∧ IntegrableOn (v i ω) (cube b l.1) ∧
        v i ω =ᵐ[volume.restrict (cube b l.1)]
          TwoLevel.solutionFun (cube b l.1) (cube_isDomain b l.1) (coeffField M.nu l.1 ω)
            (coeffField_isUniformlyElliptic M.nu_pos l.1 ω (cube_isDomain b l.1).2.1)
            (Pi.single i 1) 0 := by
    subst b
    exact hv i ω
  have hinc (y : I) :
      incrementVector M.nu_pos n l.1 l.2 0 y.1 (by simpa only [sub_zero] using y.2)
          ϑ r hr e' he' ω =
        (fun i ↦ (v i ω (x y + r • e') - v i ω (x y)) / r) := by
    funext i
    obtain ⟨hc, hi, ha⟩ := hrep i ω _ hzero
    exact incrementVector_eq_continuousEndpoints M.nu_pos l.2 0 y.1
      (by simpa only [sub_zero] using y.2) ϑ hr he' ω i hc hi ha
  have hcard : (0 : ℝ) < Fintype.card I := by
    have hz : (0 : Fin d → ℤ) ∈ I := by
      apply mem_openCubeSet_originCube_iff.mpr
      intro i
      simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_eq_mul, mul_zero]
      have hscale : 0 < (3 : ℝ) ^ (l.1 - 2) := by positivity
      constructor <;> linarith only [hscale]
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, hz⟩⟩)
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, hinc]
  rw [ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _),
    ENNReal.div_eq_inv_mul]

private theorem increment_shift_fubini {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {n k : ℤ} (hk : n ≤ k)
    [Fintype (cellIndex d n k)] {F : Ω → Vec d → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    let H (ϑ : cube (0 : Vec d) 0) (ω : Ω) :=
      (Fintype.card (cellIndex d n k) : ℝ≥0∞)⁻¹ *
        ∑ y : cellIndex d n k, F ω (latticePt n y.1 + (3 : ℝ) ^ n • ϑ.1)
    Measurable (fun ϑ ↦ ∫⁻ ω, H ϑ ω ∂μ) ∧
      (∫⁻ ϑ, ∫⁻ ω, H ϑ ω ∂μ ∂shiftMeasure d) =
        ∫⁻ ω, (⨍⁻ x in cube (0 : Vec d) k, F ω x ∂volume) ∂μ := by
  intro H
  let x (y : cellIndex d n k) (ϑ : cube (0 : Vec d) 0) :=
    latticePt n y.1 + (3 : ℝ) ^ n • ϑ.1
  have hx (y : cellIndex d n k) : Measurable (x y) :=
    (measurable_const_smul ((3 : ℝ) ^ n) |>.const_add _).comp measurable_subtype_coe
  have hH : Measurable (Function.uncurry H) :=
    (Finset.measurable_sum _ fun y _ ↦ hF.comp (measurable_snd.prodMk
      ((hx y).comp measurable_fst))).const_mul _
  have : IsFiniteMeasure (shiftMeasure d) := by
    refine ⟨?_⟩
    rw [shiftMeasure, comap_subtype_coe_apply (measurableSet_cube _ _) volume Set.univ,
      Set.image_univ, Subtype.range_coe]
    exact volume_cube_lt_top _ _
  refine ⟨hH.lintegral_prod_right, ?_⟩
  refine (lintegral_lintegral_swap (μ := shiftMeasure d) (ν := μ)
    hH.aemeasurable).trans (lintegral_congr fun ω ↦ ?_)
  have hFm : Measurable (F ω) := hF.comp measurable_prodMk_left
  change (∫⁻ ϑ, (Fintype.card (cellIndex d n k) : ℝ≥0∞)⁻¹ *
    ∑ y : cellIndex d n k, F ω (x y ϑ) ∂shiftMeasure d) = _
  have hm (y : cellIndex d n k) : Measurable (fun ϑ ↦ F ω (x y ϑ)) := hFm.comp (hx y)
  rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun y _ ↦ hm y),
    lintegral_finsetSum Finset.univ (fun y _ ↦ hm y)]
  exact (increment_laverage_partition hk hFm).symm

private theorem increment_shift_norm (M : ABKModel d) [NeZero d]
    (n : ℤ) (l : {l : ℤ // n + 2 ≤ l}) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : Book.Ch02.vecNorm e' = 1) {p : ℝ} (hp : 2 ≤ p)
    (v : Fin d → (ℤ → ShellField d) → Vec d → ℝ)
    (hm : ∀ i, Measurable (Function.uncurry (v i)))
    (hv : ∀ i ω, ContinuousOn (v i ω) (cube (0 : Vec d) l.1) ∧
      IntegrableOn (v i ω) (cube (0 : Vec d) l.1) ∧
      v i ω =ᵐ[volume.restrict (cube (0 : Vec d) l.1)]
        TwoLevel.solutionFun (cube (0 : Vec d) l.1) (cube_isDomain 0 l.1)
          (coeffField M.nu l.1 ω)
          (coeffField_isUniformlyElliptic M.nu_pos l.1 ω (cube_isDomain 0 l.1).2.1)
          (Pi.single i 1) 0) :
    let F (ω : ℤ → ShellField d) (x : Vec d) :=
      ENNReal.ofReal (Book.Ch02.vecNorm (fun i ↦ (v i ω (x + r • e') - v i ω x) / r) ^ p)
    Measurable (fun ϑ ↦ incrementCellStructure M n r hr ϑ e' he' p hp l) ∧
    (∫⁻ ϑ, incrementCellStructure M n r hr ϑ e' he' p hp l ∂shiftMeasure d) =
      ∫⁻ ω, (⨍⁻ x in cube (0 : Vec d) (l.1 - 2), F ω x ∂volume) ∂M.P.toMeasure := by
  classical
  intro F
  have hF : Measurable (Function.uncurry F) :=
    ENNReal.measurable_ofReal.comp ((Fresh.Vector.continuous_euclideanVecNorm.measurable.comp
      (measurable_increment_difference v hm e' r)).pow_const p)
  let : Fintype (cellIndex d n (l.1 - 2)) :=
    (finite_cellIndex_of_le (d := d) (by have := l.2; omega)).fintype
  let H (ϑ : cube (0 : Vec d) 0) : ℝ≥0∞ :=
    ∫⁻ ω, (Fintype.card (cellIndex d n (l.1 - 2)) : ℝ≥0∞)⁻¹ *
      ∑ y : cellIndex d n (l.1 - 2), F ω (latticePt n y.1 + (3 : ℝ) ^ n • ϑ.1) ∂M.P.toMeasure
  have hcell : (fun ϑ ↦ incrementCellStructure M n r hr ϑ e' he' p hp l) = H :=
    funext fun ϑ ↦ lintegral_congr fun ω ↦ increment_cell_integrand M n l hr he' p v hv ϑ ω
  rw [hcell]
  exact increment_shift_fubini (by have := l.2; omega) (μ := M.P.toMeasure) hF

private theorem measurable_increment_dotMoment {Ω : Type*} [MeasurableSpace Ω]
    (v : Fin d → Ω → Vec d → ℝ) (hv : ∀ i, Measurable (Function.uncurry (v i)))
    {η : Ω → Vec d} (hη : Measurable η) (e' : Vec d) (r p : ℝ) :
    Measurable (fun q : Ω × Vec d ↦ ENNReal.ofReal
      (|vecDot (fun i ↦ (v i q.1 (q.2 + r • e') - v i q.1 q.2) / r) (η q.1)| ^ p)) := by
  refine ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp ?_).pow_const p)
  unfold vecDot
  exact Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp (measurable_increment_difference v hv e' r)).mul
      ((measurable_pi_apply i).comp (hη.comp measurable_fst))

private theorem increment_haar_exchange (M : ABKModel d) (hrot : IsRotationInvariant M)
    (K L : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ → ℝ≥0∞)
    (hmK : Measurable K) (hmL : Measurable L) (σ : ℝ≥0∞) (hσ : σ ≠ ⊤)
    (heq : ∀ ω R, K (ω, R) = σ * L (envPull R.1 0 ω, R)) :
    (∫⁻ ω, ∫⁻ R, K (ω, R) ∂haarO d ∂M.P.toMeasure) =
      ∫⁻ ω, σ * (∫⁻ R, L (ω, R) ∂haarO d) ∂M.P.toMeasure := by
  let Ω := ℤ → ShellField d
  let O := ↥(Matrix.orthogonalGroup (Fin d) ℝ)
  let μ := M.P.toMeasure
  let ρ := haarO d
  let : IsProbabilityMeasure ρ := isProbabilityMeasure_haarO
  have hstat (R : O) : (∫⁻ ω, K (ω, R) ∂μ) = ∫⁻ ω, σ * L (ω, R) ∂μ := by
    have hm : Measurable (fun ω : Ω ↦ σ * L (ω, R)) := (hmL.comp measurable_prodMk_right).const_mul _
    calc
      _ = ∫⁻ ω, σ * L (envPull R.1 0 ω, R) ∂μ := lintegral_congr fun ω ↦ heq ω R
      _ = _ := by rw [← lintegral_map hm (measurable_envPull R.1 0), map_envPull M hrot R.2]
  rw [lintegral_lintegral_swap (μ := μ) (ν := ρ) (f := fun ω R ↦ K (ω, R)) hmK.aemeasurable]
  simp_rw [hstat]
  rw [lintegral_lintegral_swap (μ := ρ) (ν := μ) (f := fun R ω ↦ σ * L (ω, R))
    (((hmL.const_mul σ).comp measurable_swap).aemeasurable)]
  refine lintegral_congr fun ω ↦ ?_
  exact lintegral_const_mul' _ _ hσ

private noncomputable def increment_position_kernel [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (l : ℤ) (e e' : Vec d) (r p : ℝ)
    (t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ) : ℝ≥0∞ :=
  let u := TwoLevel.solutionFun (rotCube t.2.1 0 l) (rotCube_isDomain t.2.2 0 l)
    (coeffField ν l t.1)
    (coeffField_isUniformlyElliptic hν l t.1 (rotCube_isDomain t.2.2 0 l).2.1) e 0
  ⨍⁻ x in rotCube t.2.1 0 (l - 2),
    ENNReal.ofReal (|u (x + r • matVecMul t.2.1 e') - u x| ^ p) ∂volume

private theorem measurable_increment_position_kernel_of_reps [NeZero d] {ν : ℝ}
    (hν : 0 < ν) (l : ℤ) (e e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ (3 : ℝ) ^ (l - 2)) (p : ℝ)
    (v : Fin d → ((ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ) → Vec d → ℝ)
    (hvm : ∀ i, Measurable (Function.uncurry (v i)))
    (hv : ∀ i (t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ),
      v i t =ᵐ[volume.restrict (cube (0 : Vec d) l)]
        TwoLevel.solutionFun (cube (0 : Vec d) l) (cube_isDomain 0 l)
          (coeffField ν l (envPull t.2.1 0 t.1))
          (coeffField_isUniformlyElliptic hν l (envPull t.2.1 0 t.1) (cube_isDomain 0 l).2.1)
          (Pi.single i 1) 0) :
    Measurable (increment_position_kernel hν l e e' r p) := by
  let Ω := ℤ → ShellField d
  let O := ↥(Matrix.orthogonalGroup (Fin d) ℝ)
  let S := cube (0 : Vec d) (l - 2)
  let μS := (volume S)⁻¹ • volume.restrict S
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2
    (volume_cube_lt_top (0 : Vec d) (l - 2)).ne
  let : SFinite μS := by dsimp only [μS]; infer_instance
  let η (t : Ω × O) := matVecMul (matTranspose t.2.1) e
  have hη : Measurable η :=
    (continuous_subtype_val.matrix_transpose.matrix_mulVec continuous_const).measurable.comp
      measurable_snd
  let G (t : Ω × O) :=
    ENNReal.ofReal (r ^ p) * ∫⁻ x,
      ENNReal.ofReal (|vecDot (fun i ↦ (v i t (x + r • e') - v i t x) / r) (η t)| ^ p) ∂μS
  have heq : increment_position_kernel hν l e e' r p = G :=
    funext fun t ↦ increment_laverage_rotated_div hν l t.1 t.2 e he' hr hr' p
      (fun i ↦ v i t) (fun i ↦ hv i t)
  have hmG : Measurable G :=
    ((measurable_increment_dotMoment v hvm hη e' r p).lintegral_prod_right' (ν := μS)).const_mul _
  exact heq.symm ▸ hmG

private theorem measurable_increment_position_kernel [NeZero d] (hd : 2 ≤ d) {ν : ℝ}
    (hν : 0 < ν) (l : ℤ) (e e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ (3 : ℝ) ^ (l - 2)) (p : ℝ) :
    Measurable (increment_position_kernel hν l e e' r p) := by
  let Ω := ℤ → ShellField d
  let O := ↥(Matrix.orthogonalGroup (Fin d) ℝ)
  have hm (x : Vec d) (j k : Fin d) :
      Measurable (fun t : Ω × O ↦ coeffField ν l (envPull t.2.1 0 t.1) x j k) := by
    let B (t : O × Ω) := coeffField ν l (envPull t.1.1 0 t.2) x j k
    change Measurable (B ∘ (Prod.swap : Ω × O → O × Ω))
    have hB : Measurable B := measurable_coeffField_envPull ν l x j k
    exact hB.comp measurable_swap
  choose vR hvRm hvR using fun i : Fin d ↦ exists_measurable_cutoffSolution hd
    (isOpenBoundedConvexDomain_cube_zero l) (cube_isDomain (0 : Vec d) l) hν l
    (fun t : Ω × O ↦ envPull t.2.1 0 t.1)
    (fun x _ j k ↦ hm x j k)
    (Pi.single i 1)
  exact measurable_increment_position_kernel_of_reps hν l e e' he' hr hr' p vR hvRm
    (fun i t ↦ (hvR i t).2.2)

private theorem increment_haar_evaluate [NeZero d] (μS : Measure (Vec d)) [SFinite μS]
    {p : ℝ} (hp : 0 ≤ p) {e : Vec d} (he : Book.Ch02.vecNorm e = 1)
    {f : Vec d → Vec d} (hf : Measurable f) :
    (∫⁻ R, ∫⁻ x, ENNReal.ofReal (|vecDot (f x) (matVecMul (matTranspose R.1) e)| ^ p)
      ∂μS ∂haarO d) =
      ENNReal.ofReal (kappa d p) * ∫⁻ x, ENNReal.ofReal (Book.Ch02.vecNorm (f x) ^ p) ∂μS := by
  let O := ↥(Matrix.orthogonalGroup (Fin d) ℝ)
  let : IsProbabilityMeasure (haarO d) := isProbabilityMeasure_haarO
  let η (R : O) := matVecMul (matTranspose R.1) e
  have hη : Measurable η :=
    (continuous_subtype_val.matrix_transpose.matrix_mulVec continuous_const).measurable
  let H (q : O × Vec d) := ENNReal.ofReal (|vecDot (f q.2) (η q.1)| ^ p)
  have hmH : Measurable H := by
    refine ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp ?_).pow_const p)
    unfold vecDot
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp (hf.comp measurable_snd)).mul
        ((measurable_pi_apply i).comp (hη.comp measurable_fst))
  let Q (x : Vec d) := ENNReal.ofReal (Book.Ch02.vecNorm (f x) ^ p)
  have hmQ : Measurable Q := ENNReal.measurable_ofReal.comp
    ((Fresh.Vector.continuous_euclideanVecNorm.measurable.comp hf).pow_const p)
  change (∫⁻ R, ∫⁻ x, H (R, x) ∂μS ∂haarO d) = _
  rw [lintegral_lintegral_swap (μ := haarO d) (ν := μS) (f := fun R x ↦ H (R, x))
    hmH.aemeasurable]
  refine (lintegral_congr fun x ↦ (increment_haar_projection hp he).2 (f x)).trans ?_
  exact lintegral_const_mul _ hmQ

private theorem increment_haar_position [NeZero d] (hd : 2 ≤ d) (M : ABKModel d)
    (hrot : IsRotationInvariant M) (n : ℤ) (l : {l : ℤ // n + 2 ≤ l}) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) :
    let K := increment_position_kernel M.nu_pos l.1 e e' r p
    AEMeasurable K (M.P.toMeasure.prod (haarO d)) ∧
    AEMeasurable (fun ϑ ↦ incrementCellStructure M n r hr ϑ e' he' p hp l) (shiftMeasure d) ∧
    ∫⁻ ϑ, incrementCellStructure M n r hr ϑ e' he' p hp l ∂shiftMeasure d =
      ENNReal.ofReal (kappa d p * r ^ p)⁻¹ *
        ∫⁻ ω, (∫⁻ R, K (ω, R) ∂haarO d) ∂M.P.toMeasure := by
  classical
  intro K
  let Ω := ℤ → ShellField d
  let O := ↥(Matrix.orthogonalGroup (Fin d) ℝ)
  let μ := M.P.toMeasure
  let ρ := haarO d
  let S := cube (0 : Vec d) (l.1 - 2)
  let μS := (volume S)⁻¹ • volume.restrict S
  let σ := ENNReal.ofReal (r ^ p)
  let η (t : Ω × O) := matVecMul (matTranspose t.2.1) e
  have hr₀ : 0 < r := (zpow_pos (by norm_num) _).trans hr.1
  have hr₁ : r ≤ (3 : ℝ) ^ (l.1 - 2) :=
    hr.2.trans (zpow_le_zpow_right₀ (by norm_num) (by have := l.2; omega))
  let : IsProbabilityMeasure ρ := isProbabilityMeasure_haarO
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2
    (volume_cube_lt_top (0 : Vec d) (l.1 - 2)).ne
  let : SFinite μS := by dsimp only [μS]; infer_instance
  have hη : Measurable η := by
    refine (continuous_subtype_val.matrix_transpose.matrix_mulVec continuous_const).measurable.comp
      measurable_snd
  obtain ⟨v, hvm, hv⟩ := exists_measurable_increment_coordinates hd M.nu_pos (0 : Vec d) l.1
  let W (ω : Ω) (x : Vec d) : Vec d :=
    fun i ↦ (v i ω (x + r • e') - v i ω x) / r
  have hmW : Measurable (Function.uncurry W) := measurable_increment_difference v hvm e' r
  let A (t : Ω × O) (x : Vec d) : ℝ≥0∞ :=
    ENNReal.ofReal (|vecDot (W t.1 x) (η t)| ^ p)
  have hmK : Measurable K := measurable_increment_position_kernel hd M.nu_pos l.1
    e e' he' hr₀ hr₁ p
  have hD := increment_shift_norm M n l hr he' hp v hvm hv
  refine ⟨hmK.aemeasurable, hD.1.aemeasurable, ?_⟩
  let L (t : Ω × O) := ∫⁻ x, A t x ∂μS
  have hA : Measurable (Function.uncurry A) :=
    measurable_increment_dotMoment (fun i (t : Ω × O) ↦ v i t.1)
      (fun i ↦ (hvm i).comp (measurable_fst.fst.prodMk measurable_snd)) hη e' r p
  have hmL : Measurable L := hA.lintegral_prod_right'
  have hswap := increment_haar_exchange M hrot K L hmK hmL σ ENNReal.ofReal_ne_top
    (fun ω R ↦ increment_laverage_rotated_div M.nu_pos l.1 ω R e he' hr₀ hr₁ p
      (fun i ↦ v i (envPull R.1 0 ω)) (fun i ↦ (hv i _).2.2))
  let Q (ω : Ω) (x : Vec d) := ENNReal.ofReal (Book.Ch02.vecNorm (W ω x) ^ p)
  have hmQ : Measurable (Function.uncurry Q) :=
    ENNReal.measurable_ofReal.comp
      ((Fresh.Vector.continuous_euclideanVecNorm.measurable.comp hmW).pow_const p)
  have hp₀ := zero_le_two.trans hp
  have hκp := (increment_haar_projection hp₀ he).1
  have hHaar (ω : Ω) : (∫⁻ R, L (ω, R) ∂ρ) =
      ENNReal.ofReal (kappa d p) * ∫⁻ x, Q ω x ∂μS := by
    let P (x : Vec d) : Ω × Vec d := (ω, x)
    have hP : Measurable P := measurable_const.prodMk measurable_id
    have hm : Measurable (W ω) := hmW.comp hP
    change (∫⁻ R, ∫⁻ x, ENNReal.ofReal (|vecDot (W ω x) (matVecMul (matTranspose R.1) e)| ^ p)
      ∂μS ∂haarO d) = ENNReal.ofReal (kappa d p) *
      ∫⁻ x, ENNReal.ofReal (Book.Ch02.vecNorm (W ω x) ^ p) ∂μS
    exact increment_haar_evaluate μS hp₀ he (f := W ω) hm
  have hpos : 0 < kappa d p * r ^ p := mul_pos hκp (Real.rpow_pos_of_pos hr₀ _)
  have hbase : (∫⁻ ϑ, incrementCellStructure M n r hr ϑ e' he' p hp l ∂shiftMeasure d) = ∫⁻ ω, ∫⁻ x, Q ω x ∂μS ∂μ := by
    simpa only [setLAverage_eq'] using hD.2
  have hscaled (ω : Ω) : σ * (∫⁻ R, L (ω, R) ∂ρ) =
      ENNReal.ofReal (kappa d p * r ^ p) * ∫⁻ x, Q ω x ∂μS := by
    rw [hHaar, ← mul_assoc, mul_comm σ, ← ENNReal.ofReal_mul hκp.le]
  have hscaledInt : (∫⁻ ω, σ * (∫⁻ R, L (ω, R) ∂ρ) ∂μ) =
      ENNReal.ofReal (kappa d p * r ^ p) * ∫⁻ ω, ∫⁻ x, Q ω x ∂μS ∂μ :=
    (lintegral_congr hscaled).trans (lintegral_const_mul _
      (hmQ.lintegral_prod_right (ν := μS)))
  change _ = ENNReal.ofReal (kappa d p * r ^ p)⁻¹ * (∫⁻ ω, ∫⁻ R, K (ω, R) ∂ρ ∂μ)
  rw [hbase, hswap, hscaledInt, ENNReal.ofReal_inv_of_pos hpos, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top, one_mul]

/-- AZ Lemma 14.14: in the range, (a) for every integer `l ≥ L₀`, the normalized Haar/position formula
at `l` equals the shift integral, with AE measurability of both scalar kernels; (b) for every
shift, `z ∈ 3^nℤ^d` and `l ≥ n + 2`, the family `(𝐡_{z+□_l, z+y})_{y ∈ 3^nℤ^d ∩ □_{l−2}}` is
measurable and has the law of `(𝐡_{□_l, y})_y`. -/
theorem inc_vectors (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ (γ p : ℝ) (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ∀ (r : ℝ) (n : ℤ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)),
    ∀ (e e' : Vec d) (_he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1),
    let D := fun ϑ ↦ incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    (∀ l : {l : ℤ // n + 2 ≤ l},
      let K := fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
        let u := TwoLevel.solutionFun (rotCube t.2.1 0 l.1) (rotCube_isDomain t.2.2 0 l.1)
          (coeffField M.nu l.1 t.1)
          (coeffField_isUniformlyElliptic M.nu_pos l.1 t.1 (rotCube_isDomain t.2.2 0 l.1).2.1) e 0
        ⨍⁻ x in rotCube t.2.1 0 (l.1 - 2),
          ENNReal.ofReal (|u (x + r • matVecMul t.2.1 e') - u x| ^ p) ∂volume
      AEMeasurable K (M.P.toMeasure.prod (haarO d)) ∧
      AEMeasurable (fun ϑ ↦ D ϑ l) (shiftMeasure d) ∧
      ∫⁻ ϑ, D ϑ l ∂shiftMeasure d =
        ENNReal.ofReal (kappa d p * r ^ p)⁻¹ *
          ∫⁻ ω, (∫⁻ R, K (ω, R) ∂haarO d) ∂M.P.toMeasure) ∧
    ∀ (ϑ : cube (0 : Vec d) 0) (l : {l : ℤ // n + 2 ≤ l}) (z : Fin d → ℤ),
      let X := fun ω (y : cellIndex d n (l.1 - 2)) ↦
        incrementVector M.nu_pos n l.1 l.2 z (z + y) (by simp) ϑ r hr e' he' ω
      let Y := fun ω (y : cellIndex d n (l.1 - 2)) ↦
        incrementVector M.nu_pos n l.1 l.2 0 y (by simp) ϑ r hr e' he' ω
      AEMeasurable X M.P.toMeasure ∧ AEMeasurable Y M.P.toMeasure ∧
        Measure.map X M.P.toMeasure = Measure.map Y M.P.toMeasure := by
  classical
  have _ := hcstar
  have _ := hκ
  refine ⟨0, ?_⟩
  intro J j J₀ _ _ _
  refine ⟨1, 1, le_rfl, one_pos, le_rfl, ?_⟩
  intro c _ _
  refine ⟨1 / 256, by norm_num, le_rfl, ?_⟩
  intro γ p hp M _ hrot
  let := neZero_of_model M
  intro r n hr e e' he he' D
  refine ⟨?_, fun ϑ l z ↦ increment_family_stationary hd M hrot l.2 z ϑ hr he'⟩
  exact fun l ↦ increment_haar_position hd M hrot n l hr e e' he he' hp.2.2.1

end AnomalousScaling
