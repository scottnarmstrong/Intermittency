module

public import AZCondensed.Frozen.Defs.cellMoment
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Measurability.Rotation
import AZCondensed.Model.Basic.Domains
import Homogenization.Geometry.ConvexDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint measurability of the cell observable

Adapted from `AnomalousScaling/Prelim/Measurability/Cutoff.lean`,
`AnomalousScaling/Prelim/Pullback/Solution.lean` and
`AnomalousScaling/Prelim/Pullback/Measurable.lean`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise RealInnerProductSpace Matrix.Norms.Elementwise

namespace AZCondensed.Model

noncomputable section

variable {d : ℕ}

private theorem measurable_coeffField (ν : ℝ) (m : ℤ) :
    Measurable (coeffField (d := d) ν m) := by
  apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
  · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val)
    have heq : (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val) =
        Cutoff.coefficientCutoff ν m := by
      funext ω
      exact dite_eq_left ω.property
    rw [heq]
    exact Cutoff.measurable_coefficientCutoff ν m
  · have heq : (Cutoff.lowerTailGoodSet d)ᶜ.domRestrict (coeffField ν m) =
        fun _ ↦ RegCoeffField.constRegCoeffField (ν • (1 : Mat d)) := by
      funext ω
      exact dite_eq_right ω.property
    rw [heq]
    exact measurable_const

private theorem continuous_coeffField (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) :
    Continuous (fun x ↦ coeffField ν m ω x) := by
  classical
  refine continuous_matrix fun i j ↦ ?_
  unfold coeffField
  split_ifs with h
  · simp only [Cutoff.coefficientCutoff_apply, Matrix.add_apply]
    exact continuous_const.add (Cutoff.continuous_cutoff_entry m ⟨ω, h⟩ i j)
  · exact continuous_const

private theorem symmPart_coeffField (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) (x : Vec d) :
    symmPart (coeffField ν m ω x) = ν • (1 : Mat d) := by
  classical
  unfold coeffField
  split_ifs with h
  · exact Cutoff.symmPart_coefficientCutoff ν m ⟨ω, h⟩ x
  · rw [RegCoeffField.constRegCoeffField_apply, symmPart_eq_smul_add_transpose]
    change (1 / 2 : ℝ) • (ν • (1 : Mat d) + (ν • (1 : Mat d)).transpose) = ν • 1
    rw [Matrix.transpose_smul, Matrix.transpose_one, ← add_smul, smul_smul]
    congr 1
    ring

private theorem symmPart_rotationPull {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {ν : ℝ} {a : CoeffField d} (ha : ∀ x, symmPart (a x) = ν • (1 : Mat d)) (x : Vec d) :
    symmPart (rotationPullCoeff R a x) = ν • (1 : Mat d) := by
  let A := a (matVecMul R x)
  have he : symmPart (rotationPullCoeff R a x) = matTranspose R * symmPart A * R := by
    rw [rotationPullCoeff, symmPart_eq_smul_add_transpose, symmPart_eq_smul_add_transpose]
    change (1 / 2 : ℝ) • (R.transpose * A * R + (R.transpose * A * R).transpose) =
      R.transpose * ((1 / 2 : ℝ) • (A + A.transpose)) * R
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  rw [he, ha (matVecMul R x), Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  change ν • (R.transpose * R) = ν • 1
  rw [(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR]

private theorem uniformlyElliptic_continuous_symm {ν : ℝ} (hν : 0 < ν)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) {a : CoeffField d}
    (hc : Continuous a) (hs : ∀ x, symmPart (a x) = ν • (1 : Mat d)) :
    IsUniformlyElliptic U a := by
  refine ⟨fun i j ↦ ?_, ν, hν, ae_of_all _ fun x ζ ↦ ?_⟩
  · have hcont := hc.matrix_elem i j
    obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    exact memLp_top_of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
  · rw [← vecDot_matVecMul_symmPart, hs, smul_matVecMul, vecDot_smul_right]
    change ν * vecNormSq ζ ≤ ν * vecDot ζ ((1 : Mat d).mulVec ζ)
    rw [Matrix.one_mulVec]
    rfl

private theorem finite_cellIndex (d : ℕ) (n k : ℤ) : (cellIndex d n k).Finite := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc
    (-⌈(3 : ℝ) ^ k / 3 ^ n⌉) ⌈(3 : ℝ) ^ k / 3 ^ n⌉).subset fun z hz i _ ↦ ?_
  have h := mem_openCubeSet_originCube_iff.1 hz i
  simp only [Pi.smul_apply, smul_eq_mul] at h
  have hb : |(z i : ℝ)| ≤ (3 : ℝ) ^ k / 3 ^ n := by
    rw [le_div_iff₀ h3, ← abs_of_pos h3, ← abs_mul, mul_comm, abs_le]
    have h4 : (0 : ℝ) < 3 ^ k := zpow_pos (by norm_num) _
    exact ⟨by linarith only [h.1, h4], by linarith only [h.2, h4]⟩
  have hc := abs_le.1 (hb.trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩

private theorem cell_subset {n m : ℤ} (hnm : n + 2 ≤ m)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d n (m - 2)) :
    cube ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n ⊆ cube (0 : Vec d) m := by
  intro w hw
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hw ⊢
  have h := mem_openCubeSet_originCube_iff.1 hz
  have h2 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : (3 : ℝ) ^ (m - 2) * 9 = (3 : ℝ) ^ m := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), sub_add_cancel]
  have h4 : (0 : ℝ) < 3 ^ (m - 2) := zpow_pos (by norm_num) _
  intro i
  have hi := hw i
  have hz' := h i
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, neg_zero, zero_add] at hi hz' ⊢
  constructor <;> linarith only [hi.1, hi.2, hz'.1, hz'.2, h2, h3, h4]

private theorem convexDomain_rotCube (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (m : ℤ) : IsOpenBoundedConvexDomain (rotCube R.1 x m) := by
  refine ⟨(AZCondensed.rotCube_isDomain R.2 x m).1,
    (AZCondensed.rotCube_isDomain R.2 x m).2.isBoundedDomain, ?_⟩
  exact ((isOpenBoundedConvexDomain_openCubeSet (originCube d m)).convex.vadd x).linear_image
    (Matrix.mulVecLin R.1)

private theorem measurable_averageGrad {Ω : Type*} [MeasurableSpace Ω] {U : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] {S : Set (Vec d)}
    (hS : MeasurableSet S) (hSU : S ⊆ U) {w : Ω → ZeroTraceSobolev U}
    (hw : StronglyMeasurable w) {ξ : Ω → Vec d} (hξ : Measurable ξ) (i : Fin d) :
    Measurable fun ω ↦ volumeAverageVec S
      (fun x ↦ ξ ω + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω)) x) i := by
  let X (ω : Ω) : HilbertVectorL2 U :=
    Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec (ξ ω))
  let D := ZeroTraceSobolev.gradient (U := U)
  let χ : HilbertVectorL2 U :=
    indicatorConstLp 2 hS (measure_ne_top (volumeMeasureOn U) S) (HilbertVec.ofVec (basisVec i))
  have hX : StronglyMeasurable X :=
    ((Lp.constL 2 (volumeMeasureOn U) ℝ).continuous.comp
      (HilbertVec.continuousLinearEquivVec d).symm.continuous).comp_stronglyMeasurable hξ.stronglyMeasurable
  have hD := D.continuous.comp_stronglyMeasurable hw
  have hEq : (fun ω ↦ volumeAverageVec S
      (fun x ↦ ξ ω + hilbertVectorL2ToVectorL2 (D (w ω)) x) i) =
      fun ω ↦ (volume S).toReal⁻¹ * inner ℝ χ (X ω + D (w ω)) := by
    funext ω
    rw [show inner ℝ χ (X ω + D (w ω)) =
        ∫ x in S, inner ℝ (HilbertVec.ofVec (basisVec i)) ((X ω + D (w ω)) x)
          ∂volumeMeasureOn U from L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ _ hS _ _]
    change _ = (volume S).toReal⁻¹ * ∫ x, _ ∂(volume.restrict U).restrict S
    rw [Measure.restrict_restrict hS, Set.inter_eq_left.2 hSU]
    unfold volumeAverageVec volumeAverage
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU (Lp.coeFn_add (X ω) (D (w ω))),
      ae_restrict_of_ae_restrict_of_subset hSU (Lp.coeFn_const (p := 2)
        (μ := volumeMeasureOn U) (HilbertVec.ofVec (ξ ω))),
      ae_restrict_of_ae_restrict_of_subset hSU (coeFn_hilbertVectorL2ToVectorL2 (D (w ω)))]
      with x ha hb hc
    change (X ω + D (w ω)) x = X ω x + D (w ω) x at ha
    rw [ha, show X ω x = HilbertVec.ofVec (ξ ω) from hb, hc, HilbertVec.inner_def,
      HilbertVec.toVec_ofVec]
    change (ξ ω + (D (w ω) x).toVec) i =
      vecDot (basisVec i) (ξ ω + (D (w ω) x).toVec)
    simp [vecDot, basisVec_apply]
  rw [hEq]
  exact ((innerSL ℝ χ).continuous.comp_stronglyMeasurable (hX.add hD)).measurable.const_mul _

private theorem averageGrad_rotation [NeZero d] (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (m : ℤ) {S : Set (Vec d)} (hSU : S ⊆ cube (0 : Vec d) m)
    {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R.1 0 m) a)
    (ha' : IsUniformlyElliptic (cube (0 : Vec d) m) (rotationPullCoeff R.1 a))
    (ξ : Vec d) :
    volumeAverageVec (matVecMul R.1 '' S)
      (solutionGrad _ (AZCondensed.rotCube_isDomain R.2 0 m) a ha ξ 0) =
      matVecMul R.1 (volumeAverageVec S
        (solutionGrad _ ⟨(cube_isDomain 0 m).1, (cube_isDomain 0 m).2.1⟩
          (rotationPullCoeff R.1 a) ha' (matVecMul R.1.transpose ξ) 0)) := by
  let U := rotCube R.1 0 m
  let V := cube (0 : Vec d) m
  let e := (Matrix.UnitaryGroup.toLinearEquiv R).toContinuousLinearEquiv
  have hV : V = matVecMul R.1 ⁻¹' U := (e.injective.preimage_image V).symm
  have hVc : IsOpenBoundedConvexDomain V := by
    change IsOpenBoundedConvexDomain (cube (0 : Vec d) m)
    rw [cube, zero_vadd]
    exact isOpenBoundedConvexDomain_openCubeSet _
  have hgrad := solutionGrad_rotation R.2 (convexDomain_rotCube R 0 m) hVc hV
    (AZCondensed.rotCube_isDomain R.2 0 m) ⟨(cube_isDomain 0 m).1, (cube_isDomain 0 m).2.1⟩ ha ha' ξ
  set G := solutionGrad U (AZCondensed.rotCube_isDomain R.2 0 m) a ha ξ 0
  set G' := solutionGrad V ⟨(cube_isDomain 0 m).1, (cube_isDomain 0 m).2.1⟩
    (rotationPullCoeff R.1 a) ha' (matVecMul R.1.transpose ξ) 0
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 (cube_isDomain 0 m).2.1.measure_lt_top.ne
  have hint : ∀ i, Integrable (fun x ↦ G' x i) (volume.restrict S) := fun i ↦ by
    refine IntegrableOn.mono_set (s := S) (t := V) ?_ hSU
    refine (integrable_const _).add ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp _)).integrable one_le_two
  have hpre : S = matVecMul R.1 ⁻¹' (matVecMul R.1 '' S) := (e.injective.preimage_image S).symm
  have hmp : MeasurePreserving (matVecMul R.1) (volume.restrict S)
      (volume.restrict (matVecMul R.1 '' S)) := by
    have h := (measurePreserving_rotation R.2).restrict_preimage_emb e.toHomeomorph.measurableEmbedding
      (matVecMul R.1 '' S)
    rwa [← hpre] at h
  have hvol : volume (matVecMul R.1 '' S) = volume S := by
    have h := hmp.measure_preimage_emb e.toHomeomorph.measurableEmbedding Set.univ
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using h.symm
  have hae : ∀ᵐ x ∂volume.restrict S, G (matVecMul R.1 x) = matVecMul R.1 (G' x) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU hgrad] with x hx
    change G' x = matVecMul (matTranspose R.1) (G (matVecMul R.1 x)) at hx
    rw [hx]
    change _ = R.1.mulVec (R.1.transpose.mulVec _)
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 R.2,
      Matrix.one_mulVec]
  funext i
  change volumeAverage (matVecMul R.1 '' S) (fun x ↦ G x i) =
    ∑ j, R.1 i j * volumeAverage S (fun x ↦ G' x j)
  have hI : (∫ x in matVecMul R.1 '' S, G x i) = ∑ j, R.1 i j * ∫ x in S, G' x j := by
    rw [← setIntegral_comp_rotation R.2 hpre]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ ↦ (hint j).const_mul (R.1 i j)]
    exact integral_congr_ae (hae.mono fun x hx ↦ congrFun hx i)
  simp only [volumeAverage, hvol, hI, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem measurable_rotated_coeff (ν : ℝ) (m : ℤ) (x : Vec d) :
    Measurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      rotationPullCoeff t.2.1 (coeffField ν m t.1) x) := by
  let Ω := (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ
  have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hco : Measurable (fun t : Vec d × (ℤ → ShellField d) ↦ coeffField ν m t.2 t.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun x ω ↦ coeffField ν m ω x)
      (continuous_coeffField ν m)
      (fun x ↦ measurable_matrix_of_entries fun i j ↦
        (measurable_apply_entry x i j).comp (measurable_coeffField ν m))
  have hR : Measurable (fun t : Ω ↦ t.2.1) := measurable_subtype_coe.comp measurable_snd
  have hX : Measurable (fun t : Ω ↦ matVecMul t.2.1 x) :=
    (continuous_id.matrix_mulVec continuous_const).measurable.comp hR
  have hA := hco.comp (hX.prodMk measurable_fst)
  have he (i j : Fin d) : Measurable (fun t : Ω ↦ t.2.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hR)
  have ha (i j : Fin d) : Measurable (fun t : Ω ↦ coeffField ν m t.1 (matVecMul t.2.1 x) i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
  refine measurable_matrix_of_entries fun i j ↦ ?_
  simp only [rotationPullCoeff, Matrix.mul_apply, matTranspose]
  exact Finset.measurable_sum _ fun k _ ↦
    (Finset.measurable_sum _ fun l _ ↦ (he l i).mul (ha l k)).mul (he k j)

/-- Lemma 3.4(b), Lemma 3.4. The cell moment is jointly Borel measurable on the environment and
orthogonal group, so it is measurable for their product law. -/
theorem measurable_cellMoment (M : ABKModel d) (n m : ℤ) (e e' : Vec d) {p : ℝ}
    (hnm : n + 2 ≤ m) (hp : 1 ≤ p) :
    Measurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      cellMoment M n e e' p m t.2 t.1) := by
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  let Ω := (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ
  let V := cube (0 : Vec d) m
  have hV : IsOpen V ∧ Bornology.IsBounded V := ⟨(cube_isDomain 0 m).1, (cube_isDomain 0 m).2.1⟩
  have : IsFiniteMeasure (volumeMeasureOn V) := isFiniteMeasure_restrict.2 hV.2.measure_lt_top.ne
  let a (t : Ω) := rotationPullCoeff t.2.1 (coeffField M.nu m t.1)
  have hcm (t : Ω) : Continuous (a t) := by
    unfold a rotationPullCoeff
    exact (continuous_const.matrix_mul ((continuous_coeffField M.nu m t.1).comp
      (continuous_const.matrix_mulVec continuous_id))).matrix_mul continuous_const
  have hsym (t : Ω) (x : Vec d) : symmPart (a t x) = M.nu • (1 : Mat d) :=
    symmPart_rotationPull t.2.2 (symmPart_coeffField M.nu m t.1) x
  have hR : Measurable (fun t : Ω ↦ t.2.1) := measurable_subtype_coe.comp measurable_snd
  have hm (x : Vec d) : Measurable (fun t : Ω ↦ a t x) :=
    measurable_rotated_coeff M.nu m x
  let ha (t : Ω) := uniformlyElliptic_continuous_symm M.nu_pos hV.2 (hcm t) (hsym t)
  let ξ (t : Ω) := matVecMul t.2.1.transpose e
  have hξ : Measurable ξ := (continuous_id.matrix_transpose.matrix_mulVec continuous_const).measurable.comp hR
  have hw := stronglyMeasurable_solutionZeroTrace_continuous M.nu_pos hV a hcm hsym
    (fun x _ ↦ hm x) ha ξ hξ
  let F (t : Ω) := solutionGrad (rotCube t.2.1 0 m)
    (AZCondensed.rotCube_isDomain t.2.2 0 m) (coeffField M.nu m t.1)
    (coeffField_isUniformlyElliptic M.nu_pos m t.1 (AZCondensed.rotCube_isDomain t.2.2 0 m).2) e 0
  let f (z : Fin d → ℤ) (t : Ω) := vecDot (matVecMul t.2.1 e')
    (volumeAverageVec (rotCube t.2.1 ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) (F t))
  have hS (z : cellIndex d n (m - 2)) : Measurable (f z.val) := by
    let S := cube ((3 : ℝ) ^ n • fun i ↦ (z.val i : ℝ)) n
    have hSU : S ⊆ V := cell_subset hnm z.property
    have hSm := (cube_isDomain ((3 : ℝ) ^ n • fun i ↦ (z.val i : ℝ)) n).1.measurableSet
    have hA (i : Fin d) : Measurable (fun t : Ω ↦
        volumeAverageVec S (solutionGrad V hV (a t) (ha t) (ξ t) 0) i) :=
      measurable_averageGrad hSm hSU hw hξ i
    have heq : f z.val = fun t ↦ vecDot e'
        (volumeAverageVec S (solutionGrad V hV (a t) (ha t) (ξ t) 0)) := by
      funext t
      dsimp only [f, F]
      rw [rotCube, averageGrad_rotation t.2 m hSU _ (ha t), rotation_vecDot t.2.2]
      rfl
    rw [heq]
    exact Finset.measurable_sum _ fun i _ ↦ (hA i).const_mul (e' i)
  classical
  let : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
  unfold cellMoment
  simp only [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  exact (Finset.measurable_sum _ fun z _ ↦
    (Real.continuous_rpow_const (by linarith only [hp] : 0 ≤ p)).measurable.comp
      (continuous_abs.measurable.comp (hS z))).div_const _

end
end AZCondensed.Model
