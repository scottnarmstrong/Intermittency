module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.cellMoment
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Main.AsUpper.Sample
import AZCondensed.Model.Law.Invariance
import AZCondensed.Model.Measurability.Rotation
import AZCondensed.Prelim.Grid.Cover
import AZCondensed.Prelim.Haar.SphereLaw
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.Geometry.ConvexDomain
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Rotation and the unrotated observation vector

The pullback of a cell observation is bounded by the norm of the observation
vector in the rotated environment.

Adapted from `AnomalousScaling/Proof/Main/Observations.lean`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.AsUpper

variable {d : ℕ}

noncomputable section

private theorem asUpper_conj_cancel {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (ω : ℤ → ShellField d) :
    rotateEnvironment R.transpose (rotateEnvironment R ω) = ω := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hR
  funext k
  apply ShellField.ext
  intro x
  have hx : matVecMul R (matVecMul R.transpose x) = x := by
    change R.mulVec (R.transpose.mulVec x) = x
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  simp only [rotateEnvironment, conjShell_apply, matTranspose, Matrix.transpose_transpose, hx]
  calc
    _ = (R * R.transpose) * ω k x * (R * R.transpose) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.one_mul, Matrix.mul_one]

private theorem asUpper_rotation_embedding (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurableEmbedding (rotateEnvironment R.1) := by
  have hRt : R.1.transpose ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2
      ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2)
  let E : (ℤ → ShellField d) ≃ᵐ (ℤ → ShellField d) :=
    { toFun := rotateEnvironment R.1
      invFun := rotateEnvironment R.1.transpose
      left_inv := asUpper_conj_cancel R.2
      right_inv := by
        intro ω
        simpa only [Matrix.transpose_transpose] using asUpper_conj_cancel hRt ω
      measurable_toFun := Measurable.of_eval fun k ↦
        (continuous_conjShell R.1).measurable.comp (ShellField.measurable_shellCoordinate k)
      measurable_invFun := Measurable.of_eval fun k ↦
        (continuous_conjShell R.1.transpose).measurable.comp (ShellField.measurable_shellCoordinate k) }
  exact E.measurableEmbedding

private theorem asUpper_cutoff_sum (m : ℤ) (ω : Cutoff.CutoffSample d) (x : Vec d) :
    HasSum (fun r : ℕ ↦ ω.1 (m - (r : ℤ)) x) (Cutoff.cutoff m ω x) := by
  obtain ⟨l, hl⟩ : ∃ l : ℤ, x ∈ openCubeSet (originCube d l) := by
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (2 * ‖x‖) (show (1 : ℝ) < 3 by norm_num)
    refine ⟨l, mem_openCubeSet_originCube_iff.2 fun i ↦ ?_⟩
    rw [zpow_natCast]
    have hi := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at hi
    have hi' : |x i| < (1 / 2 : ℝ) * 3 ^ l := by linarith
    rw [neg_mul]
    exact abs_lt.mp hi'
  apply Pi.hasSum.mpr
  intro i
  apply Pi.hasSum.mpr
  intro j
  rw [Cutoff.cutoff_apply_entry]
  exact ((Cutoff.lowerTailGood_summable ω.2 l m).of_norm_bounded fun r ↦ by
    simpa only [Real.norm_eq_abs] using Cutoff.abs_entry_le_localCubeControl l
      (ω.1 (m - (r : ℤ))) hl i j).hasSum

private theorem asUpper_coeff_rotation (M : ABKModel d) (hI : IsRotationInvariant M)
    (m : ℤ) (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    Model.rotationPullCoeff R.1 (coeffField M.nu m ω) =
      (coeffField M.nu m (rotateEnvironment R.1 ω) : CoeffField d) := by
  classical
  have hgood := (shellLaw_invariant M hI 0 R.1 R.2).2.2.2 ω
  have hconst : matTranspose R.1 * (M.nu • (1 : Mat d)) * R.1 = M.nu • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    exact congrArg (M.nu • ·) ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2)
  funext x
  unfold Model.rotationPullCoeff coeffField
  by_cases h : Cutoff.LowerTailGood ω
  · have h' := hgood.mpr h
    rw [dite_eq_left h, dite_eq_left h', Cutoff.coefficientCutoff_apply, Cutoff.coefficientCutoff_apply,
      Matrix.mul_add, Matrix.add_mul, hconst]
    congr 1
    have H := (asUpper_cutoff_sum m ⟨ω, h⟩ (matVecMul R.1 x)).map
      (ShellField.conjugateContinuousLinearMap R.1) (ShellField.conjugateContinuousLinearMap R.1).continuous
    exact H.unique (asUpper_cutoff_sum m ⟨rotateEnvironment R.1 ω, h'⟩ x)
  · rw [dite_eq_right h, dite_eq_right (mt hgood.mp h), RegCoeffField.constRegCoeffField_apply,
      RegCoeffField.constRegCoeffField_apply, hconst]

private theorem asUpper_cell_dot [NeZero d] (M : ABKModel d) (hI : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (e e' : Vec d)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d)
    (z : Fin d → ℤ) (hz : z ∈ cellIndex d n (m - 2)) :
    vecDot (matVecMul R.1 e')
      (volumeAverageVec (rotCube R.1 ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n)
        (solutionGrad (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2) e 0)) =
    vecDot e' (volumeAverageVec (cube ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n)
      (harmonicCubeGrad M 0 m (rotateEnvironment R.1 ω) (matVecMul R.1.transpose e))) := by
  let S := cube ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n
  let U := rotCube R.1 0 m
  let V := cube (0 : Vec d) m
  have hV : V = matVecMul R.1 ⁻¹' U :=
    ((Matrix.UnitaryGroup.toLinearEquiv R).injective.preimage_image V).symm
  have hVc : IsOpenBoundedConvexDomain V := by
    change IsOpenBoundedConvexDomain (cube (0 : Vec d) m)
    rw [cube, zero_vadd]
    exact isOpenBoundedConvexDomain_openCubeSet _
  have hUc : IsOpenBoundedConvexDomain U :=
    ⟨(rotCube_isDomain R.2 0 m).1, (rotCube_isDomain R.2 0 m).2.isBoundedDomain,
      hVc.convex.linear_image (Matrix.mulVecLin R.1)⟩
  have hSU : S ⊆ V := by
    apply (Prelim.cube_subset_cube_iff (by omega : n ≤ m) _ _).2
    have hmargin := Prelim.latticePoint_margin (show n ≤ m - 2 by omega) hz
    have hle : (3 : ℝ) ^ (m - 2) ≤ 3 ^ m := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simp only [sub_zero]
    exact hmargin.trans (sub_le_sub_right hle _)
  let hU := rotCube_isDomain R.2 0 m
  let hC : IsOpen V ∧ Bornology.IsBounded V := ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩
  let a := (coeffField M.nu m ω : CoeffField d)
  let a' := (coeffField M.nu m (rotateEnvironment R.1 ω) : CoeffField d)
  have heq : Model.rotationPullCoeff R.1 a = a' := asUpper_coeff_rotation M hI m R ω
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  have ha' : IsUniformlyElliptic V a' :=
    coeffField_isUniformlyElliptic M.nu_pos m (rotateEnvironment R.1 ω) hC.2
  have hap : IsUniformlyElliptic V (Model.rotationPullCoeff R.1 a) := heq ▸ ha'
  have hg := Model.solutionGrad_rotation R.2 hUc hVc hV hU hC ha hap e
  have hg' : ∀ᵐ x ∂volume.restrict V,
      harmonicCubeGrad M 0 m (rotateEnvironment R.1 ω) (matVecMul R.1.transpose e) x =
      matVecMul R.1.transpose (solutionGrad U hU a ha e 0 (matVecMul R.1 x)) := by
    change ∀ᵐ x ∂volume.restrict V, solutionGrad V hC a' ha' (matVecMul R.1.transpose e) 0 x = _
    revert hg
    generalize Model.rotationPullCoeff R.1 a = b at hap heq ⊢
    subst b
    exact fun hg ↦ hg
  let G := solutionGrad U hU a ha e 0
  let G' := harmonicCubeGrad M 0 m (rotateEnvironment R.1 ω) (matVecMul R.1.transpose e)
  let E := (Matrix.UnitaryGroup.toLinearEquiv R).toContinuousLinearEquiv
  have hpre : S = matVecMul R.1 ⁻¹' (matVecMul R.1 '' S) :=
    (E.injective.preimage_image S).symm
  have hmp := (Model.measurePreserving_rotation R.2).restrict_preimage_emb
    E.toHomeomorph.measurableEmbedding (matVecMul R.1 '' S)
  rw [← hpre] at hmp
  have hvol : volume (matVecMul R.1 '' S) = volume S := by
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using
      (hmp.measure_preimage_emb E.toHomeomorph.measurableEmbedding Set.univ).symm
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 hC.2.measure_lt_top.ne
  have hint : ∀ i, Integrable (fun x ↦ G' x i) (volume.restrict S) := fun i ↦ by
    refine IntegrableOn.mono_set (s := S) (t := V) ?_ hSU
    refine (integrable_const _).add ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp _)).integrable one_le_two
  have hae : ∀ᵐ x ∂volume.restrict S, G (matVecMul R.1 x) = matVecMul R.1 (G' x) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU hg'] with x hx
    change G' x = matVecMul R.1.transpose (G (matVecMul R.1 x)) at hx
    rw [hx]
    change _ = R.1.mulVec (R.1.transpose.mulVec _)
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 R.2,
      Matrix.one_mulVec]
  have hAvg : volumeAverageVec (matVecMul R.1 '' S) G =
      matVecMul R.1 (volumeAverageVec S G') := by
    funext i
    change volumeAverage (matVecMul R.1 '' S) (fun x ↦ G x i) =
      ∑ j, R.1 i j * volumeAverage S (fun x ↦ G' x j)
    have hInt : (∫ x in matVecMul R.1 '' S, G x i) = ∑ j, R.1 i j * ∫ x in S, G' x j := by
      rw [← Model.setIntegral_comp_rotation R.2 hpre]
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ ↦ (hint j).const_mul (R.1 i j)]
      exact integral_congr_ae (hae.mono fun x hx ↦ congrFun hx i)
    simp only [volumeAverage, hvol, hInt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change vecDot (matVecMul R.1 e') (volumeAverageVec (matVecMul R.1 '' S) G) =
    vecDot e' (volumeAverageVec S G')
  rw [hAvg, Model.rotation_vecDot R.2]

variable (observation_vector_dot : ∀ {d : ℕ} (M : ABKModel d)
      (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))

include observation_vector_dot in
private theorem asUpper_lintegral_cellMoment_le
    (M : ABKModel d) (hI : IsRotationInvariant M) (n m : ℤ) (hm : n + 2 ≤ m)
    (e e' : Vec d) (he : vecNorm e = 1) {p : ℝ} (hp : 1 ≤ p)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (∫⁻ ω, ENNReal.ofReal (cellMoment M n e e' p m R ω) ∂M.P.toMeasure) ≤
      observationMoment M n e' none p m 0 := by
  classical
  have := neZero_of_model M
  let I := latticeCubeFinset d n (m - 2)
  have hI' : cellIndex d n (m - 2) = (I : Set (Fin d → ℤ)) := by
    ext z
    exact (mem_latticeCubeFinset_iff (by omega : n ≤ m - 2) z).symm
  let Y (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (latticeAverage 0 n (m - 2) fun y ↦
      vecNorm (observationVector M n e' none 0 m y ω) ^ p)
  have heR : vecNorm (matVecMul R.1.transpose e) = 1 := by
    have hRt : R.1.transpose ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2
        ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2)
    have h := Model.rotation_vecDot hRt e e
    change vecNormSq (matVecMul R.1.transpose e) = vecNormSq e at h
    rw [← vecNorm_sq_eq_vecNormSq, ← vecNorm_sq_eq_vecNormSq, he] at h
    nlinarith only [h, vecNorm_nonneg (matVecMul R.1.transpose e)]
  have hz0 : ((3 : ℝ) ^ (m - 2) • fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) := by
    ext i
    simp
  have hpoint (ω : ℤ → ShellField d) :
      ENNReal.ofReal (cellMoment M n e e' p m R ω) ≤ Y (rotateEnvironment R.1 ω) := by
    apply ENNReal.ofReal_le_ofReal
    unfold cellMoment latticeAverage
    simp only [zero_add, hI', Set.ncard_coe_finset, finsum_mem_coe_finset]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro z hz
    have hz' : z ∈ cellIndex d n (m - 2) := hI' ▸ hz
    rw [asUpper_cell_dot M hI n m hm e e' R ω z hz']
    let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)
    have hy : y ∈ cube (0 : Vec d) (m - 2) := by
      rw [cube, zero_vadd]
      exact hz'
    have hdot := observation_vector_dot M n m 0 y e' (matVecMul R.1.transpose e) hm
      ⟨0, hz0.symm⟩ ⟨z, rfl⟩ hy none (by simp) (rotateEnvironment R.1 ω)
    change vecDot (observationVector M n e' none 0 m y (rotateEnvironment R.1 ω))
      (matVecMul R.1.transpose e) =
      vecDot e' (volumeAverageVec (cube y n)
        (harmonicCubeGrad M 0 m (rotateEnvironment R.1 ω) (matVecMul R.1.transpose e))) at hdot
    rw [← hdot]
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
    simpa only [heR, mul_one] using abs_vecDot_le_vecNorm_mul_vecNorm
      (observationVector M n e' none 0 m y (rotateEnvironment R.1 ω)) (matVecMul R.1.transpose e)
  have hmp := (shellLaw_invariant M hI 0 R.1 R.2).2.1
  refine (lintegral_mono hpoint).trans_eq ?_
  rw [hmp.lintegral_comp_emb (asUpper_rotation_embedding R)]
  simp only [Y, observationMoment, hz0]

variable (cell_observation_moment_eq : ∀ {d : ℕ} (M : ABKModel d) (γ cstar : ℝ)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
    (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
    observationMoment M n e' none p m z =
      ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m)

private theorem asUpper_ofReal_normalization_mul (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {e' : Vec d} (he' : e' ≠ 0) :
    ENNReal.ofReal (normalization e' p)⁻¹ * ENNReal.ofReal (vecNorm e' ^ p) =
      ENNReal.ofReal (kappa d p)⁻¹ := by
  have hn := asUpper_normalization_pos hd hp he'
  have hk : 0 < kappa d p := (kappa_pos_le_one hd hp).1
  have hv : 0 < vecNorm e' ^ p := pos_of_mul_pos_right hn hk.le
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le)]
  apply congrArg ENNReal.ofReal
  unfold normalization
  field_simp [hk.ne', hv.ne']

private theorem asUpper_lintegral_rotStructure (M : ABKModel d) (n m : ℤ)
    (e e' : Vec d) (p : ℝ) (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (hN : 0 ≤ normalization e' p) :
    (∫⁻ ω, ENNReal.ofReal (rotStructure M n e e' p m R ω) ∂M.P.toMeasure) =
      ENNReal.ofReal (normalization e' p)⁻¹ *
        ∫⁻ ω, ENNReal.ofReal (cellMoment M n e e' p m R ω) ∂M.P.toMeasure := by
  simp only [rotStructure, ENNReal.ofReal_mul (inv_nonneg.mpr hN),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

include observation_vector_dot cell_observation_moment_eq in
private theorem asUpper_lintegral_rotStructure_le (hd : 2 ≤ d) (M : ABKModel d)
    (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (e e' : Vec d) (he : vecNorm e = 1) (he' : e' ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (∫⁻ ω, ENNReal.ofReal (rotStructure M n e e' p m R ω) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (kappa d p)⁻¹ * structureFunction M n e e' p m := by
  rw [asUpper_lintegral_rotStructure M n m e e' p R (asUpper_normalization_pos hd hp he').le]
  have hproj := asUpper_lintegral_cellMoment_le observation_vector_dot
    M hI n m hm e e' he hp R
  apply (mul_le_mul' (show ENNReal.ofReal (normalization e' p)⁻¹ ≤ _ from le_rfl) hproj).trans_eq
  rw [cell_observation_moment_eq M γ cstar hM hI n m 0 e e' hm he he' p hp,
    ← mul_assoc, asUpper_ofReal_normalization_mul hd hp he']

include observation_vector_dot cell_observation_moment_eq in
/-- Corollary 9.4 (sample expectations). The Haar sample mean is the cell structure function. A
fixed-rotation sample mean is at most the cell structure function divided by the Haar moment
constant. -/
theorem sample_rotStructure_expectations_of_inputs (hd : 2 ≤ d) (M : ABKModel d)
    (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (e e' : Vec d) (he : vecNorm e = 1) (he' : e' ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    Measurable (sampleStructure M n e e' p m) ∧
    Measurable (rotStructure M n e e' p m R) ∧
    (∀ ω, 0 ≤ rotStructure M n e e' p m R ω) ∧
    (∫⁻ ω, sampleStructure M n e e' p m ω ∂M.P.toMeasure) =
      structureFunction M n e e' p m ∧
    (∫⁻ ω, ENNReal.ofReal (rotStructure M n e e' p m R ω) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (kappa d p)⁻¹ * structureFunction M n e e' p m := by
  obtain ⟨hr, hs⟩ := asUpper_sample_measurable M n m hm e e' hp
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · have hprod : Measurable (fun ω : ℤ → ShellField d ↦ (ω, R)) :=
      measurable_id.prodMk measurable_const
    have hcomp := hr.comp hprod
    simpa only [Function.comp_def] using hcomp
  · exact asUpper_rot_nonneg M hd n m e e' he' hp R
  · exact asUpper_lintegral_sampleStructure M hd n m e e' he' hp
  · exact asUpper_lintegral_rotStructure_le observation_vector_dot cell_observation_moment_eq
      hd M γ cstar hM hI n m hm e e' he he' hp R

include observation_vector_dot cell_observation_moment_eq in
/-- Equation (9.19). The expected maximum is bounded by the sum of the two expected sample
structures. -/
theorem lintegral_maxSampleStructure_le_of_inputs (hd : 2 ≤ d) (M : ABKModel d)
    (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M)
    (n m : ℤ) (hm : n + 2 ≤ m) (e e' : Vec d) (he : vecNorm e = 1) (he' : e' ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (∫⁻ ω, maxSampleStructure M n e e' p m R ω ∂M.P.toMeasure) ≤
      (1 + ENNReal.ofReal (kappa d p)⁻¹) * structureFunction M n e e' p m := by
  obtain ⟨hs, _, _, hS, hR⟩ := sample_rotStructure_expectations_of_inputs
    observation_vector_dot cell_observation_moment_eq hd M γ cstar hM hI n m hm e e' he he' hp R
  refine (lintegral_mono fun ω ↦ max_le
    (le_add_right le_rfl) (le_add_left le_rfl)).trans ?_
  rw [lintegral_add_left hs, hS, add_mul, one_mul]
  exact add_le_add_right hR _

end
end AZCondensed.AsUpper
