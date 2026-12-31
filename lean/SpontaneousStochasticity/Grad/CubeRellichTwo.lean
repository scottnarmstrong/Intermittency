module

public import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import SpontaneousStochasticity.Cellpair.CubePoincare
import SpontaneousStochasticity.Cellpair.Projection
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Compactness into L² on triadic cubes

The finite-rank operators replace the value by its averages on open
descendants. The Poincaré estimate on each cell bounds the approximation
uniformly on the unit ball of the Sobolev graph.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ}

private noncomputable def rellichCellIndicator (Q R : Homogenization.TriadicCube d) :
    ScalarL2 (openCubeSet Q) := by
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  exact indicatorConstLp 2 (measurableSet_openCubeSet R) (measure_ne_top _ _) (1 : ℝ)

private theorem rellichCellIndicator_ae (Q R : Homogenization.TriadicCube d) :
    (rellichCellIndicator Q R : Vec d → ℝ) =ᵐ[volumeMeasureOn (openCubeSet Q)]
      (openCubeSet R).indicator (fun _ => 1) := by
  unfold rellichCellIndicator
  exact indicatorConstLp_coeFn

private noncomputable def rellichCellAverageOp (Q R : Homogenization.TriadicCube d) :
    ScalarL2 (openCubeSet Q) →L[ℝ] ScalarL2 (openCubeSet Q) :=
  (cubeVolume R)⁻¹ • ((ContinuousLinearMap.toSpanSingleton ℝ (rellichCellIndicator Q R)).comp
    (innerSL ℝ (rellichCellIndicator Q R)))

private noncomputable def rellichProjection (Q : Homogenization.TriadicCube d) (n : ℕ) :
    ScalarL2 (openCubeSet Q) →L[ℝ] ScalarL2 (openCubeSet Q) :=
  ∑ R ∈ descendantsAtDepth Q n, rellichCellAverageOp Q R

private theorem isCompactOperator_rellichProjection (Q : Homogenization.TriadicCube d) (n : ℕ) :
    IsCompactOperator (rellichProjection Q n) := by
  classical
  unfold rellichProjection
  have hid : IsCompactOperator (id : ℝ → ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := ℝ)).2 inferInstance
  let S := descendantsAtDepth Q n
  change IsCompactOperator (⇑(∑ R ∈ S, rellichCellAverageOp Q R))
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert R S hR ih =>
    rw [Finset.sum_insert hR]
    refine IsCompactOperator.add ?_ ih
    exact ((hid.comp_clm (innerSL ℝ (rellichCellIndicator Q R))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (rellichCellIndicator Q R))).smul (cubeVolume R)⁻¹

private theorem rellichCell_inner_indicator (Q R : Homogenization.TriadicCube d)
    (hRQ : openCubeSet R ⊆ openCubeSet Q) (f : ScalarL2 (openCubeSet Q)) :
    ⟪rellichCellIndicator Q R, f⟫_ℝ = ∫ x in openCubeSet R, f x := by
  rw [L2.inner_def]
  have hres : (volumeMeasureOn (openCubeSet Q)).restrict (openCubeSet R) =
      volumeMeasureOn (openCubeSet R) := by
    change (volume.restrict (openCubeSet Q)).restrict (openCubeSet R) = volume.restrict (openCubeSet R)
    rw [Measure.restrict_restrict (measurableSet_openCubeSet R), Set.inter_eq_left.mpr hRQ]
  rw [← show ∫ x, f x ∂(volumeMeasureOn (openCubeSet Q)).restrict (openCubeSet R) =
    ∫ x in openCubeSet R, f x from congrArg (fun μ : Measure (Vec d) => ∫ x, f x ∂μ) hres, ← integral_indicator (measurableSet_openCubeSet R)]
  apply integral_congr_ae
  filter_upwards [rellichCellIndicator_ae Q R] with x hx
  change ⟪rellichCellIndicator Q R x, f x⟫_ℝ = _
  rw [hx]
  by_cases h : x ∈ openCubeSet R
  · rw [indicator_of_mem h, indicator_of_mem h, Real.inner_apply, one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_left]

private theorem rellichProjection_ae_on_cell (Q : Homogenization.TriadicCube d) (n : ℕ)
    (f : ScalarL2 (openCubeSet Q)) (w : Vec d → ℝ)
    (hf : (f : Vec d → ℝ) =ᵐ[volumeMeasureOn (openCubeSet Q)] w)
    {R : Homogenization.TriadicCube d} (hR : R ∈ descendantsAtDepth Q n) :
    (rellichProjection Q n f : Vec d → ℝ) =ᵐ[volumeMeasureOn (openCubeSet R)]
      fun _ => cubeAverage R w := by
  classical
  let S := descendantsAtDepth Q n
  have hRQ := openCubeSet_subset_of_mem_descendantsAtDepth hR
  have hres : volumeMeasureOn (openCubeSet R) ≤ volumeMeasureOn (openCubeSet Q) :=
    Measure.restrict_mono hRQ le_rfl
  have hup : ∀ᵐ x ∂volumeMeasureOn (openCubeSet Q), ∀ T : S,
      rellichCellAverageOp Q T f x =
        (cubeVolume T.1)⁻¹ * (∫ y in openCubeSet T.1, f y) *
          (openCubeSet T.1).indicator (fun _ => (1 : ℝ)) x := by
    refine ae_all_iff.2 fun T => ?_
    have hTR := openCubeSet_subset_of_mem_descendantsAtDepth T.2
    let a := (cubeVolume T.1)⁻¹ * ⟪rellichCellIndicator Q T, f⟫_ℝ
    have h₁ : rellichCellAverageOp Q T f = a • rellichCellIndicator Q T := by
      simp only [rellichCellAverageOp, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_smul, a]
      rfl
    filter_upwards [Lp.coeFn_smul a (rellichCellIndicator Q T),
      rellichCellIndicator_ae Q T] with x h₁x h₂x
    change (a • rellichCellIndicator Q T : ScalarL2 (openCubeSet Q)) x =
      a * rellichCellIndicator Q T x at h₁x
    rw [h₁, h₁x, h₂x]
    dsimp only [a]
    rw [rellichCell_inner_indicator Q T hTR]
  have hsum : ∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
      rellichProjection Q n f x = ∑ T ∈ S, rellichCellAverageOp Q T f x := by
    filter_upwards [Lp.coeFn_finsetSum S (fun T => rellichCellAverageOp Q T f)] with x hx
    simpa only [rellichProjection, sum_apply, Finset.sum_apply] using hx
  filter_upwards [hup.filter_mono (ae_mono hres), hsum.filter_mono (ae_mono hres),
    ae_restrict_mem (measurableSet_openCubeSet R)] with x h₁ h₂ hx
  rw [h₂, Finset.sum_eq_single R]
  · rw [h₁ ⟨R, hR⟩, indicator_of_mem hx, mul_one, cubeAverage, setIntegral_cubeSet_eq_setIntegral_openCubeSet,
      integral_congr_ae (hf.filter_mono (ae_mono hres))]
  · intro T hT hne
    have hdis := pairwiseDisjoint_descendantsAtDepth Q n hT hR hne
    have hn : x ∉ openCubeSet T := fun h =>
      (Set.disjoint_left.1 hdis) (openCubeSet_subset_cubeSet T h) (openCubeSet_subset_cubeSet R hx)
    rw [h₁ ⟨T, hT⟩, indicator_of_notMem hn, mul_zero]
  · exact fun hn => (hn hR).elim

private theorem rellichProjection_error_sq (Q : Homogenization.TriadicCube d) (n : ℕ)
    (u : H1Function (openCubeSet Q)) :
    ‖rellichProjection Q n u.toScalarL2 - u.toScalarL2‖ ^ 2 ≤
      ((d : ℝ) * ((cubeScaleFactor Q / (3 : ℝ) ^ n) / Real.pi) ^ 2) *
        ‖u.gradToHilbertVectorL2‖ ^ 2 := by
  let U := openCubeSet Q
  let C := (d : ℝ) * ((cubeScaleFactor Q / (3 : ℝ) ^ n) / Real.pi) ^ 2
  let v := rellichProjection Q n u.toScalarL2 - u.toScalarL2
  let S := descendantsAtDepth Q n
  have hnorm : ‖v‖ ^ 2 = ∫ x in U, v x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change ⟪v x, v x⟫_ℝ = v x ^ 2
      rw [Real.inner_apply, pow_two]
  have hgrad : ‖u.gradToHilbertVectorL2‖ ^ 2 = ∫ x in U, ∑ i, (u.grad x i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [u.coeFn_gradToHilbertVectorL2] with x hx
    change ⟪u.gradToHilbertVectorL2 x, u.gradToHilbertVectorL2 x⟫_ℝ = _
    rw [hx, real_inner_self_eq_norm_sq, HilbertVec.norm_sq_eq_sum_sq]
    rfl
  have hdis : (S : Set (Homogenization.TriadicCube d)).PairwiseDisjoint openCubeSet :=
    fun R hR T hT hn => (pairwiseDisjoint_descendantsAtDepth Q n hR hT hn).mono
      (openCubeSet_subset_cubeSet R) (openCubeSet_subset_cubeSet T)
  have hi (R : Homogenization.TriadicCube d) (hR : R ∈ S) (i : Fin d) :
      Integrable (fun x => (u.grad x i) ^ 2) (volumeMeasureOn (openCubeSet R)) :=
    ((u.gradMemL2 i).mono_measure
      (Measure.restrict_mono (openCubeSet_subset_of_mem_descendantsAtDepth hR) le_rfl)).integrable_sq
  have hcell (R : Homogenization.TriadicCube d) (hR : R ∈ S) :
      (∫ x in openCubeSet R, v x ^ 2) ≤ C * ∫ x in openCubeSet R, ∑ i, (u.grad x i) ^ 2 := by
    have hRQ := openCubeSet_subset_of_mem_descendantsAtDepth hR
    have hres := ae_mono (Measure.restrict_mono hRQ (le_rfl : volume ≤ volume))
    have he : (∫ x in openCubeSet R, v x ^ 2) = ∫ x in openCubeSet R,
        (u x - cubeAverage R u.toFun) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [(rellichProjection_ae_on_cell Q n u.toScalarL2 u.toFun u.coeFn_toScalarL2 hR),
        (Lp.coeFn_sub (rellichProjection Q n u.toScalarL2) u.toScalarL2).filter_mono hres,
        u.coeFn_toScalarL2.filter_mono hres] with x h₁ h₂ h₃
      change v x = rellichProjection Q n u.toScalarL2 x - u.toScalarL2 x at h₂
      rw [h₂, h₁, h₃]
      ring
    rw [he, integral_finsetSum _ (fun i _ => hi R hR i)]
    have h := Cellpair.cellpair_cube_poincare_sq R (u.restrict (isOpen_openCubeSet R) hRQ)
    rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR] at h
    exact h
  change ‖v‖ ^ 2 ≤ C * ‖u.gradToHilbertVectorL2‖ ^ 2
  rw [hnorm, hgrad]
  have he := Cellpair.ae_eq_openCubeSet_iUnion_cellpair_descendants Q n
  rw [setIntegral_congr_set (f := fun x => v x ^ 2) he,
    setIntegral_congr_set (f := fun x => ∑ i, (u.grad x i) ^ 2) he]
  simp only [Finset.mem_coe]
  rw [integral_biUnion_finset (μ := volume) (f := fun x => v x ^ 2) S
      (fun R _ => measurableSet_openCubeSet R) hdis
        (fun R hR => ((Lp.memLp v).mono_measure
          (Measure.restrict_mono (openCubeSet_subset_of_mem_descendantsAtDepth hR) le_rfl)).integrable_sq),
    integral_biUnion_finset (μ := volume) (f := fun x => ∑ i, (u.grad x i) ^ 2) S
      (fun R _ => measurableSet_openCubeSet R) hdis
        (fun R hR => integrable_finsetSum _ (fun i _ => hi R hR i)), Finset.mul_sum]
  exact Finset.sum_le_sum hcell

/-- The value projection from the mean-zero (H^1) graph on a triadic cube
is compact into the scalar (L^2) space on the cube. -/
theorem isCompactOperator_cube_valueL2 (Q : Homogenization.TriadicCube d) :
    let _ : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
      (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
    IsCompactOperator (H1CoerciveHilbert.valueCLM (U := openCubeSet Q)) := by
  let U := openCubeSet Q
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let T := H1CoerciveHilbert.valueCLM (U := U)
  let Tₙ (n : ℕ) := (rellichProjection Q n).comp T
  have hcomp (n : ℕ) : IsCompactOperator (Tₙ n) :=
    (isCompactOperator_rellichProjection Q n).comp_clm T
  let a := Real.sqrt d * (cubeScaleFactor Q / Real.pi)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 3) _).le Real.pi_pos.le)
  have hbound (n : ℕ) : ‖Tₙ n - T‖ ≤ a / (3 : ℝ) ^ n := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg ha (by positivity))
    intro z
    let u := (H1CoerciveHilbert.toH1MeanZeroFunction z).toH1Function
    have hv : u.toScalarL2 = T z := H1CoerciveHilbert.toH1MeanZeroFunction_toScalarL2 z
    have hg : u.gradToHilbertVectorL2 = H1CoerciveHilbert.gradient z :=
      H1CoerciveHilbert.toH1MeanZeroFunction_gradToHilbertVectorL2 z
    have hgrad_le : ‖H1CoerciveHilbert.gradient z‖ ≤ ‖z‖ := WithLp.norm_snd_le _ z.1
    have h := rellichProjection_error_sq Q n u
    rw [hv, hg] at h
    change ‖rellichProjection Q n (T z) - T z‖ ≤ a / (3 : ℝ) ^ n * ‖z‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have he : (a / (3 : ℝ) ^ n * ‖z‖) ^ 2 =
        ((d : ℝ) * ((cubeScaleFactor Q / (3 : ℝ) ^ n) / Real.pi)^2) * ‖z‖ ^ 2 := by
      dsimp [a]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [he]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2)
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  apply isCompactOperator_of_tendsto (F := Tₙ) (l := atTop) ?_ (Eventually.of_forall hcomp)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => a / (3 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, div_eq_mul_inv, inv_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (3 : ℝ)⁻¹ by norm_num)
        (show (3 : ℝ)⁻¹ < 1 by norm_num)).const_mul a
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hlim

end SpontaneousStochasticity.Grad
