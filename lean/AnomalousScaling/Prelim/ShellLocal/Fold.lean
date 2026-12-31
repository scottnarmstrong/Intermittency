module

public import Homogenization.Sobolev.Foundations.CubeDirichletH2.ReflectionParentH1Graph
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import AnomalousScaling.Prelim.ShellDet.Reflection

/-!
# Folding forcings and weights across the faces of a cube

The reflection and change-of-variables facts used in the proof of (e.pre.local),
`05-preliminaries.tex:496–498`: a forcing vanishing near a point has an odd reflection vanishing on
the whole ball, and the pairing of a localized weight with the reflected gradient is the pairing of
a folded weight with the gradient on the original cube.
-/

public section

open Homogenization MeasureTheory Set
open scoped BigOperators ENNReal

namespace AnomalousScaling.Prelim.ShellLocal

variable {d : ℕ}

theorem abs_cubeDirichletOddReflectionSign (Q : TriadicCube d) (y : Vec d) :
    |cubeDirichletOddReflectionSign Q y| = 1 := by
  have h := cubeDirichletOddReflectionSign_sq Q y
  rwa [← sq_abs, sq_eq_one_iff, or_iff_left] at h
  exact fun hc => by linarith [abs_nonneg (cubeDirichletOddReflectionSign Q y)]

theorem measurable_cubeCoordinateFold (Q : TriadicCube d) :
    Measurable (cubeCoordinateFold Q) := by
  refine .of_eval fun i => ?_
  unfold cubeCoordinateFold
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const) (by fun_prop)
    (Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const) (by fun_prop)
      (by fun_prop))

private theorem measurable_foldSign (Q : TriadicCube d) (i : Fin d) :
    Measurable fun y => cubeCoordinateFoldSign Q y i := by
  unfold cubeCoordinateFoldSign
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const
      measurable_const)

theorem measurable_cubeDirichletOddReflectionSign (Q : TriadicCube d) :
    Measurable (cubeDirichletOddReflectionSign Q) :=
  Finset.measurable_prod _ fun i _ => measurable_foldSign Q i

private theorem abs_foldSign (Q : TriadicCube d) (y : Vec d) (i : Fin d) :
    |cubeCoordinateFoldSign Q y i| = 1 := by
  unfold cubeCoordinateFoldSign
  split_ifs <;> simp

/-- A forcing which vanishes on the part of an observation ball inside the unit cube has an odd
reflection which vanishes on the whole ball. -/
theorem ae_oddReflectionScalar_eq_zero [NeZero d] {F : Vec d → ℝ}
    {x : Vec d} {R : ℝ} (hx : x ∈ openCubeSet (originCube d 0))
    (hB : euclideanBall x R ⊆ openCubeSet (originCube d (0 + 1)))
    (h0 : ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d 0) ∩ euclideanBall x R), F y = 0) :
    ∀ᵐ y : Vec d, y ∈ euclideanBall x R →
      cubeDirichletOddReflectionScalar (originCube d 0) F y = 0 := by
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let V : Vec d → Vec d := fun y => F y • basisVec i
  have hle := AnomalousScaling.Prelim.ShellDet.eLpNorm_oddReflection_on_ball_le (m := 0) V hx hB
  have hzero : eLpNorm (fun y => HilbertVec.ofVec (V y)) 2
      (volume.restrict (openCubeSet (originCube d 0) ∩ euclideanBall x R)) = 0 := by
    refine eLpNorm_eq_zero_of_ae_zero ?_
    filter_upwards [h0] with y hy
    have : V y = 0 := by simp [V, hy]
    rw [this]
    rfl
  rw [hzero, mul_zero, nonpos_iff_eq_zero] at hle
  rw [eLpNorm_eq_zero_iff two_ne_zero] at hle
  refine (ae_restrict_iff' (isOpen_euclideanBall x R).measurableSet).1 ?_
  filter_upwards [hle] with y hy
  have h1 : cubeDirichletOddReflectionSign (originCube d 0) y *
      (cubeCoordinateFoldSign (originCube d 0) y i *
        (F (cubeCoordinateFold (originCube d 0) y) * basisVec i i)) = 0 :=
    congrArg (fun z : HilbertVec d => z i) hy
  have hs : cubeDirichletOddReflectionSign (originCube d 0) y ≠ 0 := fun h => by
    simpa [h] using abs_cubeDirichletOddReflectionSign (originCube d 0) y
  have hfs : cubeCoordinateFoldSign (originCube d 0) y i ≠ 0 := fun h => by
    simpa [h] using abs_foldSign (originCube d 0) y i
  have hFy : F (cubeCoordinateFold (originCube d 0) y) = 0 := by
    simpa [hs, hfs, basisVec_apply] using h1
  rw [cubeDirichletOddReflectionScalar, hFy, mul_zero]

private theorem mem_euclideanBall_of_cellFold {Q : TriadicCube d} {x y : Vec d} {R : ℝ}
    (hx : x ∈ openCubeSet Q) (hy : y ∈ openCubeSet Q) (choice : Fin d → Fin 3)
    (h : cubeFaceReflectionCellFoldMap Q choice y ∈ euclideanBall x R) :
    y ∈ euclideanBall x R := by
  change euclideanSqDist _ x < R ^ 2 at h
  change euclideanSqDist y x < R ^ 2
  refine lt_of_le_of_lt ?_ h
  simp only [euclideanSqDist, vecNormSq, vecDot, Pi.sub_apply, ← pow_two]
  refine Finset.sum_le_sum fun i _ => sq_le_sq.mpr ?_
  have hlo : ∀ z ∈ openCubeSet Q, cubeLowerFaceCoord Q i < z i := fun z hz => by
    simpa [cubeLowerFaceCoord] using (hz i).1
  have hup : ∀ z ∈ openCubeSet Q, z i < cubeUpperFaceCoord Q i := fun z hz => by
    simpa [cubeUpperFaceCoord] using (hz i).2
  have h1 := hlo x hx
  have h2 := hlo y hy
  have h3 := hup x hx
  have h4 := hup y hy
  unfold cubeFaceReflectionCellFoldMap
  split_ifs
  · rw [abs_of_nonpos (a := 2 * cubeLowerFaceCoord Q i - y i - x i) (by linarith)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact le_rfl
  · rw [abs_of_nonneg (a := 2 * cubeUpperFaceCoord Q i - y i - x i) (by linarith)]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Pairing a localized weight with the odd-reflected gradient equals pairing a folded weight with
the gradient on the original cube. -/
theorem exists_foldedWeight {x : Vec d} {R β : ℝ}
    (hx : x ∈ openCubeSet (originCube d 0)) {k : Vec d → ℝ} (hk : Measurable k)
    (hβ : ∀ y, |k y| ≤ β) (hsupp : ∀ y, k y ≠ 0 → y ∈ euclideanBall x R) (i : Fin d) :
    ∃ η : Vec d → Vec d, Measurable η ∧ (∀ y, ‖HilbertVec.ofVec (η y)‖ ≤ 3 ^ d * β) ∧
      (∀ y ∈ openCubeSet (originCube d 0), y ∉ euclideanBall x R → η y = 0) ∧
      ∀ G : Vec d → Vec d, MemVectorL2 (openCubeSet (originCube d 0)) G →
        ∫ y in openCubeSet (originCube d 0), vecDot (η y) (G y) =
          ∫ y in openCubeSet (originCube d (0 + 1)),
            k y * cubeDirichletOddReflectionVectorField (originCube d 0) G y i := by
  set Q := originCube d 0 with hQ
  let T := fun choice : Fin d → Fin 3 => cubeFaceReflectionCellFoldMap Q choice
  let W : Vec d → Vec d := fun z => k z • basisVec i
  let η0 := fun choice : Fin d → Fin 3 => cubeDirichletOddReflectionCellVectorField Q choice W
  have happ : ∀ choice y j, η0 choice y j =
      cubeDirichletOddReflectionCellSign choice *
        (cubeFaceReflectionCellFoldLinear choice (W (T choice y))) j := fun _ _ _ => rfl
  have hnorm : ∀ choice y, ‖HilbertVec.ofVec (η0 choice y)‖ = |k (T choice y)| := by
    intro choice y
    have hsq : vecNormSq (η0 choice y) = (k (T choice y)) ^ 2 := by
      have hs : cubeDirichletOddReflectionCellSign choice ^ 2 = 1 := by
        unfold cubeDirichletOddReflectionCellSign
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num
      have hj : ∀ j, η0 choice y j * η0 choice y j =
          if j = i then (k (T choice y)) ^ 2 else 0 := by
        intro j
        rw [happ, cubeFaceReflectionCellFoldLinear_apply]
        split_ifs with h1 h2 h2 <;> simp [W, basisVec_apply, h2] <;>
          linear_combination (k (T choice y)) ^ 2 * hs
      simp only [vecNormSq, vecDot, hj]
      simp
    rw [← euclideanNorm_eq_norm_ofVec, ← sq_eq_sq₀ (euclideanNorm_nonneg _) (abs_nonneg _),
      euclideanNorm_sq, hsq, sq_abs]
  have hmeas : ∀ choice, Measurable (η0 choice) := by
    intro choice
    have hT : Measurable (T choice) :=
      (measurePreserving_cubeFaceReflectionCellFoldMap Q choice).measurable
    exact (measurable_const_smul (cubeDirichletOddReflectionCellSign choice)).comp
      ((cubeFaceReflectionCellFoldLinear choice).continuous.measurable.comp
        ((hk.comp hT).smul_const (basisVec i)))
  refine ⟨fun y => ∑ choice, η0 choice y, Finset.measurable_sum _ fun c _ => hmeas c,
    fun y => ?_, fun y hy hyB => ?_, fun G hG => ?_⟩
  · have hsum : HilbertVec.ofVec (∑ choice, η0 choice y) =
        ∑ choice, HilbertVec.ofVec (η0 choice y) := by
      simp [HilbertVec.ofVec, WithLp.toLp_sum]
    rw [hsum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ =>
      (hnorm c y).trans_le (hβ _)).trans_eq ?_)
    simp
  · refine Finset.sum_eq_zero fun c _ => ?_
    have hk0 : k (T c y) = 0 := by
      by_contra hne
      exact hyB (mem_euclideanBall_of_cellFold hx hy c (hsupp _ hne))
    have hW : W (T c y) = 0 := by simp [W, hk0]
    funext j
    rw [happ, hW, map_zero, Pi.zero_apply, mul_zero]
  have hint : ∀ c, Integrable (fun y => vecDot (η0 c y) (G y))
      (volume.restrict (openCubeSet Q)) := by
    intro c
    have : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
      refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
      exact (isOpenBoundedConvexDomain_openCubeSet Q).isBoundedDomain.isBounded.measure_lt_top
    refine integrable_finsetSum _ fun j _ => ?_
    refine ((hG.eval j).integrable one_le_two).bdd_mul (c := β)
      ((measurable_pi_apply j).comp (hmeas c)).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    refine le_trans ?_ ((hnorm c y).trans_le (hβ _))
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (HilbertVec.ofVec (η0 c y)) j
  have hcell : ∀ c, ∀ z ∈ openCubeSet (cubeFaceReflectionCellCube Q c),
      k z * cubeDirichletOddReflectionVectorField Q G z i =
        vecDot (η0 c (T c z)) (G (T c z)) := by
    intro c z hz
    have hTT : T c (T c z) = z := cubeFaceReflectionCellFoldMap_involutive Q c z
    have h1 : vecDot (W z) (cubeDirichletOddReflectionVectorField Q G z) =
        k z * cubeDirichletOddReflectionVectorField Q G z i := by
      simp [W, vecDot, basisVec_apply]
    have h2 : η0 c (T c z) = cubeDirichletOddReflectionCellSign c •
        cubeFaceReflectionCellFoldLinear c (W z) := by
      funext j
      rw [happ, hTT]
      rfl
    rw [← h1, h2, cubeDirichletOddReflectionVectorField_eq_cellVectorField_of_mem_cellCube
      Q c G hz]
    change vecDot (W z) (cubeDirichletOddReflectionCellSign c •
        cubeFaceReflectionCellFoldLinear c (G (T c z))) =
      vecDot (cubeDirichletOddReflectionCellSign c •
        cubeFaceReflectionCellFoldLinear c (W z)) (G (T c z))
    rw [vecDot_smul_right, vecDot_smul_left (cubeDirichletOddReflectionCellSign c)
      (cubeFaceReflectionCellFoldLinear c (W z)), vecDot_cubeFaceReflectionCellFoldLinear_left]
  have hcellint : ∀ c, Integrable
      (fun z => k z * cubeDirichletOddReflectionVectorField Q G z i)
      (volume.restrict (openCubeSet (cubeFaceReflectionCellCube Q c))) := by
    intro c
    refine (integrable_cubeFaceReflectionCellCube_comp_cellFoldMap (choice := c)
      (hint c)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet _)] with z hz
    exact (hcell c z hz).symm
  rw [hQ, setIntegral_openCubeSet_succ_originCube_eq_cubeFaceReflectionBlockSet, ← hQ,
    setIntegral_cubeFaceReflectionBlockSet_cellCube Q _ hcellint]
  have hc : ∀ c, ∫ z in openCubeSet (cubeFaceReflectionCellCube Q c),
      k z * cubeDirichletOddReflectionVectorField Q G z i =
        ∫ y in openCubeSet Q, vecDot (η0 c y) (G y) := by
    intro c
    rw [setIntegral_congr_fun (measurableSet_openCubeSet _) (hcell c)]
    exact setIntegral_cubeFaceReflectionCellCube_comp_cellFoldMap Q c
      fun y => vecDot (η0 c y) (G y)
  simp_rw [hc]
  rw [← integral_finsetSum _ fun c _ => hint c]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [vecDot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-! ## The affine change of variables -/

/-- The change of variables `y ↦ S y + c`. -/
theorem map_affine_restrict {S : ℝ} (hS : 0 < S) (c : Vec d) (A : Set (Vec d)) :
    MeasurableEmbedding (fun y : Vec d => S • y + c) ∧
      Measure.map (fun y : Vec d => S • y + c)
          (volume.restrict ((fun y => S • y + c) ⁻¹' A)) =
        ENNReal.ofReal ((S ^ d)⁻¹) • volume.restrict A := by
  have he : MeasurableEmbedding (fun y : Vec d => S • y + c) :=
    ((Homeomorph.smulOfNeZero S hS.ne').trans (Homeomorph.addRight c)).measurableEmbedding
  refine ⟨he, ?_⟩
  have hmap : Measure.map (fun y : Vec d => S • y + c) volume =
      ENNReal.ofReal ((S ^ d)⁻¹) • volume := by
    rw [show (fun y : Vec d => S • y + c) = (fun z => z + c) ∘ fun y => S • y from rfl,
      ← Measure.map_map (measurable_add_const c) (measurable_const_smul S),
      Measure.map_addHaar_smul volume hS.ne', Measure.map_smul, map_add_right_eq_self,
      Module.finrank_fin_fun, abs_of_pos (by positivity)]
    exact (measurable_add_const c).aemeasurable
  rw [← he.restrict_map, hmap, Measure.restrict_smul]

end AnomalousScaling.Prelim.ShellLocal
