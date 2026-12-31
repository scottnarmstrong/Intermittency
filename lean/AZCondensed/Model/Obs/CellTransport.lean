module

public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.rotCube_isDomain
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Model.Law.Invariance
public import Homogenization.CoarseGraining.Definitions
import AZCondensed.Model.Measurability.Rotation
import AZCondensed.Prelim.DirichletMap.Rotation
import Algsuperdiff.Section3.Cutoff.Symmetry
import Algsuperdiff.Section5.Field.StreamField
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PartDomainZeroTrace
import Homogenization.Sobolev.H1.Translation

/-! # Cell-gradient averages under rotation and translation.

Adapted from `AnomalousScaling/Prelim/Pullback/Cells.lean` and
`AnomalousScaling/Prelim/Pullback/Solution.lean`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise Topology

namespace AZCondensed.Model

open DirichletMap

variable {d : ℕ}

private theorem coeffField_rotation (M : ABKModel d) (hI : IsRotationInvariant M)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ) (ω : ℤ → ShellField d) :
    rotationPullCoeff R.1 (coeffField M.nu m ω) = coeffField M.nu m (rotateEnvironment R.1 ω) := by
  classical
  have hg := (shellLaw_invariant M hI 0 R.1 R.2).2.2.2 ω
  have hidentity :
      matTranspose R.1 * (M.nu • (1 : Mat d)) * R.1 = M.nu • (1 : Mat d) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    change M.nu • (R.1.transpose * R.1) = M.nu • 1
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2]
  funext x
  by_cases h : Cutoff.LowerTailGood ω
  · have h' := hg.2 h
    simp only [rotationPullCoeff, coeffField, dite_eq_left h, dite_eq_left h', Cutoff.coefficientCutoff_apply,
      Matrix.mul_add, Matrix.add_mul, hidentity]
    congr 1
    let x' := matVecMul R.1 x
    obtain ⟨k, hk⟩ := Algsuperdiff.Section5.Field.exists_nat_mem_openOriginCube x'
    obtain ⟨l, hl⟩ := Algsuperdiff.Section5.Field.exists_nat_mem_openOriginCube x
    have hlim (i j : Fin d) : Tendsto (fun q ↦ Cutoff.finiteLowerCutoff m q ω x' i j) atTop
        (𝓝 (Cutoff.cutoff m ⟨ω, h⟩ x' i j)) :=
      (Cutoff.lowerTailGood_tendstoUniformlyOn_finiteLowerCutoff_entry h k m i j).tendsto_at hk
    have hlim' (i j : Fin d) : Tendsto
        (fun q ↦ Cutoff.finiteLowerCutoff m q (rotateEnvironment R.1 ω) x i j) atTop
        (𝓝 (Cutoff.cutoff m ⟨rotateEnvironment R.1 ω, h'⟩ x i j)) :=
      (Cutoff.lowerTailGood_tendstoUniformlyOn_finiteLowerCutoff_entry h' l m i j).tendsto_at hl
    have hmat : Tendsto (fun q ↦ (Cutoff.finiteLowerCutoff m q ω x' : Mat d)) atTop
        (𝓝 (Cutoff.cutoff m ⟨ω, h⟩ x')) :=
      tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ hlim i j
    have hmat' : Tendsto (fun q ↦ (Cutoff.finiteLowerCutoff m q (rotateEnvironment R.1 ω) x : Mat d)) atTop
        (𝓝 (Cutoff.cutoff m ⟨rotateEnvironment R.1 ω, h'⟩ x)) :=
      tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ hlim' i j
    have hlin : Continuous (fun A : Mat d ↦ matTranspose R.1 * A * R.1) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    refine tendsto_nhds_unique ((hlin.tendsto _).comp hmat) (hmat'.congr fun q ↦ ?_)
    have hsum (v : Vec d) (W : ℤ → ShellField d) :
        (Cutoff.finiteLowerCutoff m q W v : Mat d) = ∑ r ∈ Finset.range q, W (m - r) v := by
      ext i j
      simpa only [Matrix.sum_apply] using Cutoff.finiteLowerCutoff_apply_entry_eq_sum_range_desc m q W v i j
    simp only [Function.comp_apply, hsum, rotateEnvironment, conjShell_apply, Matrix.mul_sum, Matrix.sum_mul, x']
  · have h' : ¬ Cutoff.LowerTailGood (rotateEnvironment R.1 ω) := fun h' ↦ h (hg.1 h')
    simpa only [rotationPullCoeff, coeffField, dite_eq_right h, dite_eq_right h', RegCoeffField.constRegCoeffField_apply] using hidentity

private theorem coeffField_translation (z : Vec d) (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) :
    (fun x ↦ coeffField ν m ω (x + z)) = fun x ↦ coeffField ν m (ShellField.translateSequence z ω) x := by
  classical
  funext x
  by_cases h : Cutoff.LowerTailGood ω
  · rw [coeffField, dite_eq_left h, coeffField, dite_eq_left (Cutoff.lowerTailGood_translate z h)]
    exact (congrArg (fun a : RegCoeffField d ↦ a x)
      (Cutoff.coefficientCutoff_translateCutoffSample ν m z ⟨ω, h⟩)).symm
  · have h' : ¬ Cutoff.LowerTailGood (ShellField.translateSequence z ω) := by
      intro hg
      apply h
      have he : ShellField.translateSequence (-z) (ShellField.translateSequence z ω) = ω := by
        funext k
        exact ShellField.ext fun y ↦ by
          simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc,
            neg_add_cancel, add_zero]
      rw [← he]
      exact Cutoff.lowerTailGood_translate (-z) hg
    simp only [coeffField, dite_eq_right h, dite_eq_right h', RegCoeffField.constRegCoeffField_apply]

private theorem cube_translate_observation (z y : Vec d) (m : ℤ) :
    cube (z + y) m = (fun x ↦ x + z) '' cube y m := by
  rw [cube, cube, ← Set.image_vadd, ← Set.image_vadd, Set.image_image]
  exact Set.image_congr fun x _ ↦ by simp only [vadd_eq_add]; abel

private theorem observation_solutionGrad_translate [NeZero d] (z : Vec d) (m : ℤ)
    {a : CoeffField d} (ha : IsUniformlyElliptic (cube z m) a) (ξ : Vec d)
    (ha' : IsUniformlyElliptic (cube (0 : Vec d) m) (fun x ↦ a (x + z))) :
    let V := cube (0 : Vec d) m
    let U := cube z m
    let hV : IsOpen V ∧ Bornology.IsBounded V := ⟨(cube_isDomain 0 m).1, (cube_isDomain 0 m).2.1⟩
    let hU : IsOpen U ∧ Bornology.IsBounded U := ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
    ∀ᵐ x ∂volume.restrict V, solutionGrad U hU a ha ξ 0 (x + z) =
      solutionGrad V hV _ ha' ξ 0 x := by
  intro V U hV hU
  have hdom (y : Vec d) : IsOpenBoundedConvexDomain (cube y m) :=
    ⟨(cube_isDomain y m).1, (cube_isDomain y m).2.1.isBoundedDomain,
      (convex_openCubeSet (originCube d m)).vadd y⟩
  let T (x : Vec d) := x + z
  have hpre : V = T ⁻¹' U := by
    rw [show U = T '' V by simpa only [add_zero] using cube_translate_observation z 0 m]
    exact ((Homeomorph.addRight z).injective.preimage_image _).symm
  have hmp : MeasurePreserving T (volume.restrict V) (volume.restrict U) := by
    rw [hpre]
    exact (measurePreserving_add_right volume z).restrict_preimage_emb (Homeomorph.addRight z).measurableEmbedding U
  let w := solutionZeroTrace U hU a ha ξ 0
  let w' := solutionZeroTrace V hV (fun x ↦ a (x + z)) ha' ξ 0
  obtain ⟨u, huf, hug⟩ := ZeroTraceSobolev.exists_h10Function (hdom z) w
  have hback : translateSet (-z) U = V := by
    ext x
    rw [mem_translateSet_iff_sub_mem, sub_neg_eq_add, hpre]
    rfl
  obtain ⟨v, hvf, hvg⟩ : ∃ v : H10Function V,
      v.toH1Function.toFun = (fun x ↦ u.toH1Function.toFun (T x)) ∧
        v.toH1Function.grad = (fun x ↦ u.toH1Function.grad (T x)) := by
    have h (W : Set (Vec d)) (hW : translateSet (-z) U = W) :
        ∃ v : H10Function W, v.toH1Function.toFun = (fun x ↦ u.toH1Function.toFun (T x)) ∧
          v.toH1Function.grad = (fun x ↦ u.toH1Function.grad (T x)) := by
      subst W
      refine ⟨u.translate (-z), funext fun x ↦ ?_, funext fun x ↦ ?_⟩
      · change u.toH1Function.toFun (x - -z) = _
        rw [sub_neg_eq_add]
      · change u.toH1Function.grad (x - -z) = _
        rw [sub_neg_eq_add]
    exact h V hback
  let v₀ := ZeroTraceSobolev.ofH10Function v
  have hfv : ZeroTraceSobolev.toL2 v₀ =ᵐ[volume.restrict V]
      fun x ↦ ZeroTraceSobolev.toL2 w (T x) := by
    rw [show ZeroTraceSobolev.toL2 v₀ = v.toH1Function.toScalarL2 from ZeroTraceSobolev.toL2_ofH10Function v,
      ← huf]
    filter_upwards [v.toH1Function.coeFn_toScalarL2,
      hmp.quasiMeasurePreserving.ae u.toH1Function.coeFn_toScalarL2] with x hx hx'
    rw [hx, hx', hvf]
  have hcoord : (fun x ↦ solutionFun U hU a ha ξ 0 (T x)) =ᵐ[volume.restrict V]
      fun x ↦ solutionFun V hV _ ha' ξ 0 x + vecDot ξ z := by
    have hrot (j : ℤ) : rotCube (1 : Mat d) z j = cube z j := by
      rw [rotCube, show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec, Set.image_id]
    have h (W : Set (Vec d)) (he : W = rotCube (1 : Mat d) z m)
        (hW : IsOpen W ∧ Bornology.IsBounded W) (haW : IsUniformlyElliptic W a) :
        (fun x ↦ solutionFun W hW a haW ξ 0 (T x)) =ᵐ[volume.restrict V]
          fun x ↦ solutionFun V hV _ ha' ξ 0 x + vecDot ξ z := by
      subst W
      have h := solutionFun_rigidPull (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) z m haW ξ
      have hMv (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
      have htr : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
      have hPull : rigidPull (1 : Mat d) z a = (fun x ↦ a (x + z)) := by
        funext x
        rw [rigidPull, htr, hMv, Matrix.one_mul, Matrix.mul_one]
      dsimp only at h
      simpa only [htr, hPull, hMv, T] using h
    exact h U (hrot m).symm hU ha
  have hvw : v₀ = w' := by
    apply ZeroTraceSobolev.eq_of_toL2_eq (hdom 0)
    apply Lp.ext
    filter_upwards [hfv, hcoord] with x hf hx
    dsimp only [solutionFun, T] at hf hx
    rw [show vecDot ξ (x + z) = vecDot ξ x + vecDot ξ z from dotProduct_add _ _ _] at hx
    change ZeroTraceSobolev.toL2 v₀ x = ZeroTraceSobolev.toL2 w' x
    rw [hf]
    change vecDot ξ x + vecDot ξ z + ZeroTraceSobolev.toL2 w (x + z) =
      vecDot ξ x + ZeroTraceSobolev.toL2 w' x + vecDot ξ z at hx
    linarith only [hx]
  have hg₀ := ZeroTraceSobolev.gradient_ofH10Function v
  rw [show ZeroTraceSobolev.ofH10Function v = w' from hvw] at hg₀
  change (fun x ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (T x)) =ᵐ[_]
    fun x ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') x
  rw [hg₀, ← hug]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
    v.toH1Function.coeFn_gradToHilbertVectorL2,
    hmp.quasiMeasurePreserving.ae (coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2),
    hmp.quasiMeasurePreserving.ae u.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hvg]
  rfl

theorem harmonicCubeGrad_average_translate (M : ABKModel d) (n m : ℤ) (z y ξ : Vec d)
    (hS : cube y n ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) :
    volumeAverageVec (cube (z + y) n) (harmonicCubeGrad M z m ω ξ) =
      volumeAverageVec (cube y n) (harmonicCubeGrad M 0 m (ShellField.translateSequence z ω) ξ) := by
  let _ := neZero_of_model M
  let a := coeffField M.nu m ω
  let b := coeffField M.nu m (ShellField.translateSequence z ω)
  have he : (fun x ↦ a (x + z)) = (b : CoeffField d) := coeffField_translation z M.nu m ω
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1
  have hb := coeffField_isUniformlyElliptic M.nu_pos m (ShellField.translateSequence z ω) (cube_isDomain 0 m).2.1
  have hg := observation_solutionGrad_translate z m ha ξ (he ▸ hb : IsUniformlyElliptic (cube 0 m) _)
  have hg' (c : CoeffField d) (hc : c = (b : CoeffField d)) (hc' : IsUniformlyElliptic (cube 0 m) c) :
      solutionGrad (cube 0 m) ⟨(cube_isDomain 0 m).1, (cube_isDomain 0 m).2.1⟩ c hc' ξ 0 = harmonicCubeGrad M 0 m (ShellField.translateSequence z ω) ξ := by
    subst c
    rfl
  dsimp only at hg
  rw [hg' _ he] at hg
  let T (x : Vec d) := x + z
  let S := cube y n
  let S' := cube (z + y) n
  have hem := (Homeomorph.addRight z).measurableEmbedding
  have himg : S' = T '' S := cube_translate_observation z y n
  have hpre : T ⁻¹' S' = S := himg ▸ (Homeomorph.addRight z).injective.preimage_image S
  have hmp := (measurePreserving_add_right volume z).restrict_preimage_emb hem S'
  rw [hpre] at hmp
  have hvol : volume S' = volume S := by
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using
      (hmp.measure_preimage_emb hem Set.univ).symm
  funext i
  have hv : volume (cube (z + y) n) = volume (cube y n) := hvol
  simp only [volumeAverageVec, volumeAverage, hv]
  rw [← hmp.integral_comp hem]
  congr 1
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hS hg).mono fun x hx ↦ congrFun hx i)

private theorem observation_averageVec_rotation (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Set (Vec d)) (G G' : Vec d → Vec d)
    (hgrad : ∀ᵐ x ∂volume.restrict S, G' x =
      matVecMul (matTranspose R.1) (G (matVecMul R.1 x)))
    (hint : ∀ i, IntegrableOn (fun x ↦ G' x i) S) :
    volumeAverageVec (matVecMul R.1 '' S) G = matVecMul R.1 (volumeAverageVec S G') := by
  let e := (Matrix.UnitaryGroup.toLinearEquiv R).toContinuousLinearEquiv
  have hpre : S = matVecMul R.1 ⁻¹' (matVecMul R.1 '' S) := (e.injective.preimage_image S).symm
  have hem := e.toHomeomorph.measurableEmbedding
  have hmp := (measurePreserving_rotation R.2).restrict_preimage_emb hem (matVecMul R.1 '' S)
  rw [← hpre] at hmp
  have hvol : volume (matVecMul R.1 '' S) = volume S := by
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using
      (hmp.measure_preimage_emb hem Set.univ).symm
  have hae : ∀ᵐ x ∂volume.restrict S, G (matVecMul R.1 x) = matVecMul R.1 (G' x) := by
    filter_upwards [hgrad] with x hx
    rw [hx]
    change _ = R.1.mulVec (R.1.transpose.mulVec _)
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 R.2, Matrix.one_mulVec]
  funext i
  change volumeAverage (matVecMul R.1 '' S) (fun x ↦ G x i) =
    ∑ j, R.1 i j * volumeAverage S (fun x ↦ G' x j)
  have hI' : (∫ x in matVecMul R.1 '' S, G x i) = ∑ j, R.1 i j * ∫ x in S, G' x j := by
    rw [← hmp.integral_comp hem]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ ↦ (hint j).const_mul (R.1 i j)]
    exact integral_congr_ae (hae.mono fun x hx ↦ congrFun hx i)
  simp only [volumeAverage, hvol, hI', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem rotated_solutionGrad_average (M : ABKModel d) (hI : IsRotationInvariant M)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (m : ℤ)
    {S : Set (Vec d)} (hS : S ⊆ cube (0 : Vec d) m)
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    haveI := neZero_of_model M
    volumeAverageVec (matVecMul R.1 '' S)
      (solutionGrad _ (AZCondensed.rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (AZCondensed.rotCube_isDomain R.2 0 m).2) ξ 0) =
      matVecMul R.1 (volumeAverageVec S
        (harmonicCubeGrad M 0 m (rotateEnvironment R.1 ω) (matVecMul R.1.transpose ξ))) := by
  let _ := neZero_of_model M
  let U := rotCube R.1 0 m
  let V := cube (0 : Vec d) m
  let e := (Matrix.UnitaryGroup.toLinearEquiv R).toContinuousLinearEquiv
  have hV : V = matVecMul R.1 ⁻¹' U := (e.injective.preimage_image V).symm
  have hVc : IsOpenBoundedConvexDomain V := by
    change IsOpenBoundedConvexDomain (cube (0 : Vec d) m)
    rw [cube, zero_vadd]
    exact isOpenBoundedConvexDomain_openCubeSet _
  have hUc : IsOpenBoundedConvexDomain U :=
    ⟨(AZCondensed.rotCube_isDomain R.2 0 m).1,
      (AZCondensed.rotCube_isDomain R.2 0 m).2.isBoundedDomain,
      hVc.convex.linear_image (Matrix.mulVecLin R.1)⟩
  let hU := AZCondensed.rotCube_isDomain R.2 0 m
  have hC : IsOpen V ∧ Bornology.IsBounded V := ⟨(cube_isDomain 0 m).1, (cube_isDomain 0 m).2.1⟩
  let a := coeffField M.nu m ω
  let b := coeffField M.nu m (rotateEnvironment R.1 ω)
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  have hb := coeffField_isUniformlyElliptic M.nu_pos m (rotateEnvironment R.1 ω) hC.2
  have he := coeffField_rotation M hI R m ω
  let G := solutionGrad U hU a ha ξ 0
  let G' := harmonicCubeGrad M 0 m (rotateEnvironment R.1 ω) (matVecMul R.1.transpose ξ)
  have hp (c : CoeffField d) (hc : c = (b : CoeffField d)) (hc' : IsUniformlyElliptic V c) :
      solutionGrad V hC c hc' (matVecMul R.1.transpose ξ) 0 = G' := by
    subst c
    rfl
  have hEll : IsUniformlyElliptic V (rotationPullCoeff R.1 a) := by
    change IsUniformlyElliptic V (rotationPullCoeff R.1 (coeffField M.nu m ω))
    rw [he]
    exact hb
  let G₀ := solutionGrad V hC (rotationPullCoeff R.1 a) hEll (matVecMul R.1.transpose ξ) 0
  have hG₀ : G₀ = G' := hp _ he hEll
  have hgrad : ∀ᵐ x ∂volume.restrict V, G₀ x =
      matVecMul (matTranspose R.1) (G (matVecMul R.1 x)) :=
    solutionGrad_rotation R.2 hUc hVc hV hU hC ha hEll ξ
  rw [hG₀] at hgrad
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hC.2.measure_lt_top.ne
  have hint (i : Fin d) : IntegrableOn (fun x ↦ G' x i) S := by
    apply IntegrableOn.mono_set _ hS
    refine (integrable_const _).add ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp _)).integrable one_le_two
  exact observation_averageVec_rotation R S G G'
    (ae_restrict_of_ae_restrict_of_subset hS hgrad) hint

end AZCondensed.Model
