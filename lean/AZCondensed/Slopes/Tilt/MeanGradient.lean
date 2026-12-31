module

public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.cellIndex
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Geometry.SignedPermutation
import AZCondensed.Model.Law.Invariance
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Model.Series.Realization
import AZCondensed.Frozen.ae_eq_freshTensor_iff
import Homogenization.PDE.DirichletRHS
import Algsuperdiff.Section3.Provider.Homogenization.UnionDirectionNet
import AZCondensed.Model.Measurability.Rotation
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.DirichletMap.Linearity
import Algsuperdiff.Section3.Cutoff.Symmetry
import Homogenization.Probability.RandomField
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Signed-permutation covariance of the mean cell gradient.

The scalarization uses sign flips and coordinate swaps as in
`AnomalousScaling/FirstOrder/Mean/Symmetry.lean`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

private theorem tilt_cube_signedPerm {R : Mat d} (hR : IsSignedPermutationMatrix R)
    (j : ℤ) (x : Vec d) :
    matVecMul R x ∈ cube (0 : Vec d) j ↔ x ∈ cube (0 : Vec d) j := by
  classical
  obtain ⟨σ, s, hs, hentries⟩ := hR
  have h (i : Fin d) : matVecMul R x (σ i) = s i * x i := by
    change (∑ k, R (σ i) k * x k) = _
    rw [Finset.sum_eq_single i]
    · simp [hentries]
    · intro k _ hki
      simp [hentries, σ.injective.ne hki.symm]
    · simp
  simp only [Prelim.mem_cube_iff_coord, Pi.zero_apply, sub_zero]
  have h' (i : Fin d) : |matVecMul R x (σ i)| = |x i| := by
    rw [h, abs_mul]
    rcases hs i with hi | hi <;> simp [hi]
  exact ⟨fun H i ↦ (h' i) ▸ H (σ i), fun H i ↦ by
    obtain ⟨k, rfl⟩ := σ.surjective i
    rw [h']
    exact H k⟩

private theorem tilt_coeff_rotate (M : ABKModel d) (hI : IsRotationInvariant M)
    {R : Mat d} (hR : IsSignedPermutationMatrix R) (j : ℤ) (ω : ℤ → ShellField d) :
    (coeffField M.nu j (rotateEnvironment R ω) : CoeffField d) =
      Model.rotationPullCoeff R (coeffField M.nu j ω) := by
  have hRO : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' _ _).2 hR.transpose_mul_self
  by_cases hg : Cutoff.LowerTailGood ω
  · have he : (Cutoff.rotateCutoffSample R hR ⟨ω, hg⟩).val = rotateEnvironment R ω := by
      funext k
      apply ShellField.ext
      intro x
      rw [Cutoff.rotateCutoffSample_val, ShellField.rotateSequence_apply, ShellField.rotate_apply]
      rfl
    have hg' := (shellLaw_invariant M hI (0 : Vec d) R hRO).2.2.2 ω |>.2 hg
    have hc := congrArg (fun a : RegCoeffField d ↦ (a : CoeffField d))
      (Cutoff.coefficientCutoff_rotateCutoffSample M.nu j R hR ⟨ω, hg⟩)
    rw [coeffField, dite_eq_left hg', coeffField, dite_eq_left hg]
    exact (show (⟨rotateEnvironment R ω, hg'⟩ : Cutoff.CutoffSample d) =
      Cutoff.rotateCutoffSample R hR ⟨ω, hg⟩ from Subtype.ext he.symm) ▸ hc
  · have hg' : ¬ Cutoff.LowerTailGood (rotateEnvironment R ω) := fun h ↦
      hg (((shellLaw_invariant M hI (0 : Vec d) R hRO).2.2.2 ω).1 h)
    rw [coeffField, dite_eq_right hg', coeffField, dite_eq_right hg]
    funext x
    change M.nu • (1 : Mat d) = matTranspose R * (M.nu • (1 : Mat d)) * R
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hR.transpose_mul_self]

private theorem tilt_integrable_cell_grad (M : ABKModel d) (j : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    Integrable (harmonicCubeGrad M 0 j ω ξ) (volume.restrict (cube (0 : Vec d) (j - 2))) := by
  let V := cube (0 : Vec d) j
  let U := cube (0 : Vec d) (j - 2)
  have hUV : U ⊆ V := fun x hx ↦ Prelim.mem_cube_iff_coord.2 fun i ↦
    (Prelim.mem_cube_iff_coord.1 hx i).trans_le
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain (0 : Vec d) j).2.1.measure_lt_top.ne
  apply Integrable.mono_measure _ (Measure.restrict_mono hUV le_rfl)
  unfold harmonicCubeGrad solutionGrad
  exact ((memLp_const (p := (2 : ℝ≥0∞)) ξ).add (Lp.memLp _)).integrable one_le_two

private theorem tilt_average_grad_rotate (M : ABKModel d) (hI : IsRotationInvariant M)
    {R : Mat d} (hR : IsSignedPermutationMatrix R) (j : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    volumeAverageVec (cube 0 (j - 2))
      (harmonicCubeGrad M 0 j (rotateEnvironment R ω) (matVecMul (matTranspose R) ξ)) =
    matVecMul (matTranspose R) (volumeAverageVec (cube 0 (j - 2))
      (harmonicCubeGrad M 0 j ω ξ)) := by
  have := neZero_of_model M
  have hRO : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' _ _).2 hR.transpose_mul_self
  let U := cube (0 : Vec d) j
  let W := cube (0 : Vec d) (j - 2)
  have hW : W ⊆ U := fun x hx ↦ Prelim.mem_cube_iff_coord.2 fun i ↦
    (Prelim.mem_cube_iff_coord.1 hx i).trans_le
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain 0 j).1, (Model.cube_isDomain 0 j).2.1⟩
  have hUc : IsOpenBoundedConvexDomain U := by
    dsimp only [U]
    rw [cube, zero_vadd]
    exact isOpenBoundedConvexDomain_openCubeSet _
  have hUp : U = matVecMul R ⁻¹' U := Set.ext fun _ ↦ (tilt_cube_signedPerm hR _ _).symm
  have hWp : W = matVecMul R ⁻¹' W := Set.ext fun _ ↦ (tilt_cube_signedPerm hR _ _).symm
  have hc := tilt_coeff_rotate M hI hR j ω
  have ha := coeffField_isUniformlyElliptic M.nu_pos j ω hU.2
  have ha' := coeffField_isUniformlyElliptic M.nu_pos j (rotateEnvironment R ω) hU.2
  rw [hc] at ha'
  have hg := Model.solutionGrad_rotation hRO hUc hUc hUp hU hU ha ha' ξ
  let G := harmonicCubeGrad M 0 j ω ξ
  let G' := harmonicCubeGrad M 0 j (rotateEnvironment R ω) (matVecMul (matTranspose R) ξ)
  have hGr : G' =ᵐ[volume.restrict W] fun x ↦ matVecMul (matTranspose R) (G (matVecMul R x)) := by
    refine ae_restrict_of_ae_restrict_of_subset hW ?_
    have aux (b : CoeffField d) (hb : IsUniformlyElliptic U b)
        (he : b = Model.rotationPullCoeff R (coeffField M.nu j ω)) :
        ∀ᵐ x ∂volume.restrict U,
          solutionGrad U hU b hb (matVecMul (matTranspose R) ξ) 0 x =
            matVecMul (matTranspose R) (G (matVecMul R x)) := by
      subst b
      exact hg
    exact aux _ (coeffField_isUniformlyElliptic M.nu_pos j (rotateEnvironment R ω) hU.2) hc
  have hG := tilt_integrable_cell_grad M j ω ξ
  funext i
  change _ * (∫ x in W, G' x i) = ∑ k, matTranspose R i k * (_ * (∫ x in W, G x k))
  rw [integral_congr_ae (hGr.mono fun x hx ↦ congrFun hx i)]
  change _ * (∫ x in W, ∑ k, matTranspose R i k * G (matVecMul R x) k) = _
  rw [Model.setIntegral_comp_rotation hRO hWp (fun x ↦ ∑ k, matTranspose R i k * G x k)]
  rw [integral_finsetSum _ (fun k _ ↦ (hG.eval k).const_mul _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring

private theorem tilt_average_grad_linear (M : ABKModel d) (j : ℤ) (ω : ℤ → ShellField d)
    (r : ℝ) (ξ η : Vec d) :
    volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω (r • ξ + η)) =
      r • volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) +
      volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω η) := by
  have := neZero_of_model M
  let U := cube (0 : Vec d) j
  let W := cube (0 : Vec d) (j - 2)
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain 0 j).1, (Model.cube_isDomain 0 j).2.1⟩
  have hW : W ⊆ U := fun x hx ↦ Prelim.mem_cube_iff_coord.2 fun i ↦
    (Prelim.mem_cube_iff_coord.1 hx i).trans_le
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  let a := (coeffField M.nu j ω : CoeffField d)
  let ha : IsUniformlyElliptic U a := coeffField_isUniformlyElliptic M.nu_pos j ω hU.2
  let D := fun ζ : Vec d ↦ solutionZeroTrace U hU a ha ζ 0
  let G := (hilbertVectorL2ToVectorL2 (U := U)).comp ZeroTraceSobolev.gradient
  have h := (DirichletMap.solution_smul_add hU ha r ξ η 0 0).1
  simp only [smul_zero, add_zero] at h
  have he : harmonicCubeGrad M 0 j ω (r • ξ + η) =ᵐ[volume.restrict U]
      fun x ↦ r • harmonicCubeGrad M 0 j ω ξ x + harmonicCubeGrad M 0 j ω η x := by
    change (fun x ↦ r • ξ + η + G (D (r • ξ + η)) x) =ᵐ[_]
      fun x ↦ r • (ξ + G (D ξ) x) + (η + G (D η) x)
    change D (r • ξ + η) = r • D ξ + D η at h
    rw [h, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (r • G (D ξ)) (G (D η)), Lp.coeFn_smul r (G (D ξ))]
      with x hx hx'
    rw [hx, Pi.add_apply, hx', Pi.smul_apply, smul_add]
    abel
  have hξ := tilt_integrable_cell_grad M j ω ξ
  have hη := tilt_integrable_cell_grad M j ω η
  funext i
  simp only [volumeAverageVec, volumeAverage, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hW he).mono
    fun x hx ↦ congrFun hx i)]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [integral_add ((hξ.eval i).const_mul r) (hη.eval i), integral_const_mul]
  ring

/-- Equation (8.29) (commutant). The mean gradient map is linear and commutes with every signed
permutation, so it is scalar. The cell expectations are integrable once the basis columns are. -/
theorem mean_cell_gradient_commutant (M : ABKModel d) (hI : IsRotationInvariant M) (j : ℤ)
    (hcol : ∀ i : Fin d, Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
      (harmonicCubeGrad M 0 j ω (Pi.single i 1))) M.P.toMeasure) :
    let G := fun ω ξ ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ)
    let F := fun ξ ↦ ∫ ω, G ω ξ ∂M.P.toMeasure
    (∀ ξ, Integrable (fun ω ↦ G ω ξ) M.P.toMeasure) ∧ IsLinearMap ℝ F ∧
    (∀ R : Mat d, IsSignedPermutationMatrix R → ∀ ξ,
      F (matVecMul R ξ) = matVecMul R (F ξ)) ∧ ∃ a : ℝ, ∀ ξ, F ξ = a • ξ := by
  classical
  have := neZero_of_model M
  intro G F
  let A (ω : ℤ → ShellField d) : Mat d := fun i k ↦ G ω (Pi.single k 1) i
  have hA (ω) (ξ) : matVecMul (A ω) ξ = G ω ξ :=
    matVecMul_of_linear_columns (G ω) (tilt_average_grad_linear M j ω) ξ
  have hG (ξ : Vec d) : Integrable (fun ω ↦ G ω ξ) M.P.toMeasure := by
    apply Integrable.of_eval
    intro i
    have H (ω : ℤ → ShellField d) :
        G ω ξ i = ∑ k, ξ k * G ω (Pi.single k 1) i := by
      rw [← hA]
      change (∑ k, _ * _) = _
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp only [H]
    exact integrable_finsetSum _ fun k _ ↦ ((hcol k).eval i).const_mul _
  have hlin (c : ℝ) (ξ η : Vec d) : F (c • ξ + η) = c • F ξ + F η := by
    have h (ω : ℤ → ShellField d) : G ω (c • ξ + η) = c • G ω ξ + G ω η :=
      tilt_average_grad_linear M j ω c ξ η
    have hs : Integrable (fun ω ↦ c • G ω ξ) M.P.toMeasure := (hG ξ).smul c
    calc
      _ = ∫ ω, c • G ω ξ + G ω η ∂M.P.toMeasure :=
        integral_congr_ae (Filter.Eventually.of_forall h)
      _ = (∫ ω, c • G ω ξ ∂M.P.toMeasure) + F η := integral_add hs (hG η)
      _ = _ := congrArg (· + F η) (integral_smul c (fun ω ↦ G ω ξ))
  have hzero : F 0 = 0 := by
    have h := hlin 1 0 0
    simpa only [smul_zero, zero_add, one_smul, left_eq_add] using h
  have hcov (R : Mat d) (hR : IsSignedPermutationMatrix R) (ξ : Vec d) :
      F (matVecMul (matTranspose R) ξ) = matVecMul (matTranspose R) (F ξ) := by
    have hRO := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).2 hR.transpose_mul_self
    have hmp := (shellLaw_invariant M hI (0 : Vec d) R hRO).2.1
    let T := ShellField.matVecContinuousLinearMap (matTranspose R)
    change (∫ ω, G ω (matVecMul (matTranspose R) ξ) ∂M.P.toMeasure) =
      T (∫ ω, G ω ξ ∂M.P.toMeasure)
    rw [← T.integral_comp_comm (hG ξ)]
    calc
      _ = ∫ ω, G ω (matVecMul (matTranspose R) ξ)
          ∂Measure.map (rotateEnvironment R) M.P.toMeasure := by rw [hmp.map_eq]
      _ = ∫ ω, G (rotateEnvironment R ω) (matVecMul (matTranspose R) ξ) ∂M.P.toMeasure :=
        integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸
          (hG (matVecMul (matTranspose R) ξ)).aestronglyMeasurable)
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall
        (tilt_average_grad_rotate M hI hR j ξ))
  have hcomm (R : Mat d) (hR : IsSignedPermutationMatrix R) (ξ : Vec d) :
      F (matVecMul R ξ) = matVecMul R (F ξ) := by
    simpa only [matTranspose, Matrix.transpose_transpose] using hcov _ hR.transpose ξ
  let B : Mat d := fun i k ↦ F (Pi.single k 1) i
  have hB (ξ : Vec d) : matVecMul B ξ = F ξ :=
    matVecMul_of_linear_columns F hlin ξ
  have hBc (R : Mat d) (hR : IsSignedPermutationMatrix R) : R * B * matTranspose R = B := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change matVecMul R (matVecMul B (matVecMul (matTranspose R) _)) = matVecMul B _
    simp only [hB, hcov R hR]
    change R.mulVec ((matTranspose R).mulVec _) = _
    rw [Matrix.mulVec_mulVec, hR.mul_transpose_self, Matrix.one_mulVec]
  obtain ⟨a, ha⟩ : IsScalarMatrix B :=
    isScalarMatrix_of_isSignFlipInvariant_of_isSwapInvariant
      (fun i ↦ by
        simpa only [matTranspose, signFlipMatrix, Matrix.diagonal_transpose] using
          hBc _ (isSignedPermutationMatrix_signFlipMatrix i))
      (fun i k ↦ by
        simpa only [matTranspose, Matrix.transpose_swap] using
          hBc _ (isSignedPermutationMatrix_swap i k))
  refine ⟨hG, ⟨?_, ?_⟩, hcomm, a, fun ξ ↦ ?_⟩
  · intro ξ η
    simpa only [one_smul] using hlin 1 ξ η
  · intro c ξ
    simpa only [add_zero, hzero] using hlin c ξ 0
  · rw [← hB, ha, smul_matVecMul]
    change a • (1 : Mat d).mulVec ξ = _
    rw [Matrix.one_mulVec]

private theorem tilt_fresh_zero (M : ABKModel d) (x : Vec d) (j : ℤ)
    (ω : ℤ → ShellField d) : freshTensor M x j 0 ω =ᵐ[volume.restrict (cube x j)] 0 := by
  have := neZero_of_model M
  refine ((ae_eq_freshTensor_iff M x j 0 ω 0).2 fun ξ ↦ ?_).symm
  let U := cube x j
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain x j).1, (Model.cube_isDomain x j).2.1⟩
  let G := (hilbertVectorL2ToVectorL2 (U := U)).comp ZeroTraceSobolev.gradient
  have hsol : freshSolutionZeroTrace M x j 0 ω ξ = 0 := by
    unfold freshSolutionZeroTrace
    dsimp only
    symm
    apply (eq_solution_iff U hU _ _ _ _ _).2
    intro v
    let σ := sigmaBar M (j - (0 : ℕ))
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
    obtain ⟨v₀, _, hv⟩ := Model.exists_h10Function_of_isOpen hU.1 v
    have hv' : G v =ᵐ[volume.restrict U] v₀.toH1Function.grad := by
      filter_upwards [v₀.toH1Function.coeFn_gradToHilbertVectorL2,
        coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)] with y h₁ h₂
      change hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) y = _
      rw [h₂, ← hv, h₁]
      rfl
    have hzero : (∫ y in U, vecDot (σ • ξ) (G v y)) = 0 :=
      (integral_congr_ae (hv'.mono fun _ hy ↦ congrArg (vecDot (σ • ξ)) hy)).trans
        (integral_vecDot_const_zeroTraceGrad_eq_zero v₀ (σ • ξ))
    have hforce : ∀ y, matVecMul (ShellField.sum (Finset.Ioc (j - ((0 : ℕ) : ℤ)) j) ω y) ξ = 0 := by
      intro y
      simp only [Nat.cast_zero, sub_zero, Finset.Ioc_self, ShellField.sum_apply, Finset.sum_empty]
      exact Matrix.zero_mulVec _
    have hgzero : G 0 =ᵐ[volume.restrict U] (0 : Vec d → Vec d) := by
      rw [map_zero]
      exact Lp.coeFn_zero (μ := volume.restrict U) (E := Vec d) (p := 2)
    have hl : (fun y ↦ vecDot (matVecMul (σ • (1 : Mat d)) (ξ + G 0 y)) (G v y)) =ᵐ[volume.restrict U]
        fun y ↦ vecDot (σ • ξ) (G v y) := by
      filter_upwards [hgzero] with y hy
      rw [hy, Pi.zero_apply, add_zero, smul_matVecMul, matVecMul_one_signedPerm]
    change (∫ y in U, vecDot (matVecMul (σ • (1 : Mat d)) (ξ + G 0 y)) (G v y)) = _
    rw [integral_congr_ae hl, hzero]
    symm
    apply neg_eq_zero.mpr
    rw [← integral_zero (μ := volume.restrict U) (α := Vec d) (G := ℝ)]
    apply integral_congr_ae
    let f := fun y : Vec d ↦ matVecMul (ShellField.sum (Finset.Ioc (j - ((0 : ℕ) : ℤ)) j) ω y) ξ
    have hz : f = 0 := funext hforce
    have hf : MemLp f 2 (volume.restrict U) := by rw [hz]; exact MemLp.zero
    filter_upwards [hf.coeFn_toLp] with y hy
    change vecDot (hf.toLp f y) (G v y) = 0
    rw [hy, hz, Pi.zero_apply, vecDot_zero_left]
  rw [hsol]
  change ∀ᵐ y ∂volume.restrict U, matVecMul ((0 : Vec d → Mat d) y) ξ = G 0 y
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero (μ := volume.restrict U) (E := Vec d) (p := 2)] with y hy
  rw [hy, Pi.zero_apply, Pi.zero_apply]
  exact Matrix.zero_mulVec ξ

/-- Equation (8.29). The mean cell gradient at each integer scale is multiplication by a scalar
within order `√γ` of one. -/
theorem mean_cell_gradient_bias_of_inputs (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_obs_direct :
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      let m : ℤ := n + 2 + g
      ∀ k ∈ cellIndex d n (m - 2),
        let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)
        let D := fun ω ↦ observationVector M n e' obs 0 m y ω -
          matVecMul (matTranspose (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
        AEMeasurable D M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, (ENNReal.ofReal (Book.Ch02.vecNorm (D ω))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ j : ℤ, ∃ b : ℝ, |b| ≤ C * Real.sqrt γ ∧ ∀ ξ : Vec d,
      let G := fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ)
      Integrable G M.P.toMeasure ∧ (∫ ω, G ω ∂M.P.toMeasure) = (1 + b) • ξ := by
  obtain ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀', H⟩ := e_obs_direct
  refine ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hr M hM hR j
  have := neZero_of_model M
  let μ := M.P.toMeasure
  let G := fun ω ξ ↦ volumeAverageVec (cube (0 : Vec d) (j - 2)) (harmonicCubeGrad M 0 j ω ξ)
  let e (i : Fin d) : Vec d := Pi.single i 1
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hg : ((0 : ℕ) : ℤ) ≤ 3 * (J : ℤ) * blockLength γ := by positivity
  have hzero : (0 : Fin d → ℤ) ∈ cellIndex d (j - 2) (j - 2) := by
    change ((3 : ℝ) ^ (j - 2) • fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) ∈
      openCubeSet (originCube d (j - 2))
    simp only [Pi.zero_apply, Int.cast_zero, ← Pi.zero_def, smul_zero]
    have hpos : 0 < (1 / 2 : ℝ) * (3 : ℝ) ^ (j - 2) := by positivity
    apply mem_openCubeSet_originCube_iff.2
    intro i
    simp only [Pi.zero_apply]
    exact ⟨by linarith only [hpos], hpos⟩
  have hcell : cube (0 : Vec d) (j - 2) ⊆ cube (0 : Vec d) j := fun x hx ↦
    Prelim.mem_cube_iff_coord.2 fun i ↦ (Prelim.mem_cube_iff_coord.1 hx i).trans_le
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hfresh (ω : ℤ → ShellField d) :
      volumeAverageMat (cube (0 : Vec d) (j - 2)) (freshTensor M 0 j 0 ω) = 0 := by
    have h := ae_restrict_of_ae_restrict_of_subset hcell (tilt_fresh_zero M 0 j ω)
    ext i k
    exact volumeAverage_eq_zero_of_integral_eq_zero
      ((integral_congr_ae (h.mono fun _ hy ↦ congrFun (congrFun hy i) k)).trans (by simp))
  have hentry (i k : Fin d) :
      let D := fun ω ↦ G ω (e k) i - e i k
      Integrable D μ ∧ (∫⁻ ω, ENNReal.ofReal |D ω| ∂μ) ≤ ENNReal.ofReal (C * Real.sqrt γ) := by
    intro f
    have hei : vecNorm (e i) = 1 := Algsuperdiff.Section3.Provider.Homogenization.vecNorm_single_one i
    have H' := H γ hγ hγmax p hp hr M hM hR (j - 2) (e i) hei none 0 hg (0 : Fin d → ℤ)
      (by simpa using hzero)
    have hD (ω : ℤ → ShellField d) :
        observationVector M (j - 2) (e i) none 0 j 0 ω k =
          G ω (e k) i := by
      change (e i) ⬝ᵥ G ω (e k) = _
      exact single_one_dotProduct i _
    have hy : (3 : ℝ) ^ (j - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
      simp only [Pi.zero_apply, Int.cast_zero, ← Pi.zero_def, smul_zero]
    have hj : j - 2 + 2 + ((0 : ℕ) : ℤ) = j := by omega
    dsimp only at H'
    rw [hj, hy] at H'
    simp only [hfresh, add_zero, matTranspose, Matrix.transpose_one, matVecMul_one_signedPerm] at H'
    obtain ⟨hmeas, hbound⟩ := H'
    have hn (ω : ℤ → ShellField d) :
        |f ω| ≤ vecNorm (observationVector M (j - 2) (e i) none 0 j 0 ω - e i) := by
      simpa only [f, vecNorm, Real.norm_eq_abs, Pi.sub_apply, hD] using
        PiLp.norm_apply_le (WithLp.toLp 2 (observationVector M (j - 2) (e i) none 0 j 0 ω - e i)) k
    have Hf : (∫⁻ ω, ENNReal.ofReal |f ω| ∂μ) ≤ ENNReal.ofReal (C * Real.sqrt γ) :=
      (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hn ω)).trans
      (by simpa only [one_div_one, ENNReal.rpow_one, one_mul] using hbound 1 le_rfl (by linarith))
    refine ⟨⟨?_, ?_⟩, Hf⟩
    · have hme : AEStronglyMeasurable (fun ω ↦
          (observationVector M (j - 2) (e i) none 0 j 0 ω - e i) k) μ :=
        ((measurable_pi_apply k).comp_aemeasurable hmeas).aestronglyMeasurable
      simpa only [f, Pi.sub_apply, hD] using hme
    · apply (hasFiniteIntegral_iff_norm _).2
      simpa only [Real.norm_eq_abs] using Hf.trans_lt ENNReal.ofReal_lt_top
  have hcol (k : Fin d) : Integrable (fun ω ↦ G ω (e k)) μ := by
    apply Integrable.of_eval
    intro i
    have H := (hentry i k).1.add (integrable_const (e i k))
    change Integrable (fun ω ↦ G ω (e k) i - e i k + e i k) μ at H
    simpa only [sub_add_cancel] using H
  obtain ⟨hG, _, _, a, ha⟩ := mean_cell_gradient_commutant M hR j hcol
  change ∀ ξ, (∫ ω, G ω ξ ∂μ) = a • ξ at ha
  refine ⟨a - 1, ?_, fun ξ ↦ ⟨hG ξ, ?_⟩⟩
  · let f := fun ω ↦ G ω (e 0) 0 - e 0 0
    have hf := (hentry 0 0).1
    have hfa : (∫ ω, f ω ∂μ) = a - 1 := by
      change (∫ ω, G ω (e 0) 0 - e 0 0 ∂μ) = _
      rw [integral_sub ((hG (e 0)).eval 0) (integrable_const _),
        ← eval_integral (fun i ↦ (hG (e 0)).eval i), ha (e 0)]
      simp [e]
    rw [← hfa]
    refine (norm_integral_le_integral_norm f).trans ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hf.aestronglyMeasurable.norm]
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by positivity : 0 ≤ C * Real.sqrt γ)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hentry 0 0).2
  · simpa only [add_comm 1 (a - 1), sub_add_cancel] using ha ξ

end

end AZCondensed.Slopes
