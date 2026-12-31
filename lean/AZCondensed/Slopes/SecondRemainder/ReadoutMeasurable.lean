module

public import AZCondensed.Frozen.Defs.defectObservation
import AZCondensed.Slopes.SecondRemainder.FreshMeasurable
import AZCondensed.Slopes.SecondRemainder.HarmonicMeasurable
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Measurability of the averaged gradients and point observations of the remainder. -/

public section

open MeasureTheory Homogenization Filter DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Topology RealInnerProductSpace

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem measurable_affineSlope_of_l2 {Ω : Type*} [MeasurableSpace Ω]
    (z : Vec d) (c : ℤ) (F : Ω → ScalarL2 (cube z c)) (hF : StronglyMeasurable F)
    (f : Ω → Vec d → ℝ)
    (hf : ∀ ω, (F ω : Vec d → ℝ) =ᵐ[volume.restrict (cube z c)] f ω) :
    Measurable (fun ω ↦ affineSlope z c (f ω)) := by
  let V := cube z c
  have hV : IsOpen V ∧ Bornology.IsBounded V :=
    ⟨(Model.cube_isDomain z c).1, (Model.cube_isDomain z c).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn V) := isFiniteMeasure_restrict.2 hV.2.measure_lt_top.ne
  apply measurable_pi_iff.2
  intro i
  have hx : MemLp (fun x : Vec d ↦ x i) 2 (volumeMeasureOn V) := by
    refine MemLp.of_bound (continuous_apply i).aestronglyMeasurable
      (|z i| + (1 / 2) * (3 : ℝ) ^ c) ?_
    have hVm : @MeasurableSet (Vec d) MeasurableSpace.pi V := hV.1.measurableSet
    filter_upwards [ae_restrict_mem hVm] with x hx
    rw [Real.norm_eq_abs, show x i = z i + (x i - z i) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (Prelim.mem_cube_iff_coord.1 hx i).le)
  let ψ (x : Vec d) := x i - z i
  have hψ : MemLp ψ 2 (volumeMeasureOn V) := hx.sub (memLp_const (z i))
  let v : ScalarL2 V := hψ.toLp ψ
  have he (ω : Ω) : affineSlope z c (f ω) i =
      (12 * (3 : ℝ) ^ (-2 * c) * (volume V).toReal⁻¹) * ⟪v, F ω⟫ := by
    rw [L2.inner_def]
    change 12 * (3 : ℝ) ^ (-2 * c) * ((volume V).toReal⁻¹ *
      ∫ x in V, f ω x * (x i - z i)) = _
    rw [← mul_assoc]
    apply congrArg (12 * (3 : ℝ) ^ (-2 * c) * (volume V).toReal⁻¹ * ·)
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp, hf ω] with x hx hfx
    rw [show v x = ψ x from hx, hfx, RCLike.inner_apply]
    simp [ψ]
  simp_rw [he]
  exact ((innerSL ℝ v).continuous.comp_stronglyMeasurable hF).measurable.const_mul _

private theorem remainder_measurable_l2_representatives (M : ABKModel d) (m L c : ℤ) (z z' : Vec d)
    (hS : cube z (L - 2) ⊆ cube (0 : Vec d) m) (hV : cube z' c ⊆ cube z L)
    (hW : cube z L ⊆ cube (0 : Vec d) m) (ξ : Vec d) :
    ∃ (F : (ℤ → ShellField d) → ScalarL2 (cube z' c))
        (G : (ℤ → ShellField d) → VectorL2 (cube z' c)),
      StronglyMeasurable F ∧ StronglyMeasurable G ∧ ∀ ω,
        (F ω : Vec d → ℝ) =ᵐ[volume.restrict (cube z' c)] threeScaleRemainderFun M m L c z z' ω ξ ∧
        (G ω : Vec d → Vec d) =ᵐ[volume.restrict (cube z' c)] threeScaleRemainderGrad M m L c z z' ω ξ := by
  let V := cube z' c
  let Ω := ℤ → ShellField d
  have hP := measurable_freshPairMatrix_centered M z m L hS
  have hp (ξ : Vec d) : Measurable (fun ω : Ω ↦ matVecMul (freshPairMatrix M 0 z m L ω) ξ) :=
    (continuous_id.matrix_mulVec continuous_const).measurable.comp hP
  have H (ξ : Vec d) :
      ∃ (F : Ω → ScalarL2 V) (G : Ω → VectorL2 V),
        StronglyMeasurable F ∧ StronglyMeasurable G ∧ ∀ ω,
          (F ω : Vec d → ℝ) =ᵐ[volume.restrict V] twoLevelDifference M m L z ω ξ ∧
          (G ω : Vec d → Vec d) =ᵐ[volume.restrict V]
            harmonicCubeGrad M 0 m ω ξ -
              harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ) := by
    obtain ⟨U, DU, hU, hDU, hu⟩ := harmonicCube_measurable_l2_representatives M 0 m
      (fun _ ↦ ξ) measurable_const
    obtain ⟨W, DW, hWf, hDW, hw⟩ := harmonicCube_measurable_l2_representatives M z L _ (hp ξ)
    obtain ⟨U', hU', hu'⟩ := exists_measurable_restricted_l2 (hV.trans hW) U hU
    obtain ⟨DU', hDU', hdu'⟩ := exists_measurable_restricted_l2 (hV.trans hW) DU hDU
    obtain ⟨W', hW', hw'⟩ := exists_measurable_restricted_l2 hV W hWf
    obtain ⟨DW', hDW', hdw'⟩ := exists_measurable_restricted_l2 hV DW hDW
    have H₁ (ω : Ω) : (U' ω : Vec d → ℝ) =ᵐ[volume.restrict V] harmonicCubeFun M 0 m ω ξ :=
      (hu' ω).trans (ae_restrict_of_ae_restrict_of_subset (hV.trans hW) (hu ω).1)
    have H₂ (ω : Ω) : (W' ω : Vec d → ℝ) =ᵐ[volume.restrict V]
        harmonicCubeFun M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ) :=
      (hw' ω).trans (ae_restrict_of_ae_restrict_of_subset hV (hw ω).1)
    have H₃ (ω : Ω) : (DU' ω : Vec d → Vec d) =ᵐ[volume.restrict V] harmonicCubeGrad M 0 m ω ξ :=
      (hdu' ω).trans (ae_restrict_of_ae_restrict_of_subset (hV.trans hW) (hu ω).2)
    have H₄ (ω : Ω) : (DW' ω : Vec d → Vec d) =ᵐ[volume.restrict V]
        harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ) :=
      (hdw' ω).trans (ae_restrict_of_ae_restrict_of_subset hV (hw ω).2)
    exact ⟨U' - W', DU' - DW', hU'.sub hW', hDU'.sub hDW', fun ω ↦
      ⟨(Lp.coeFn_sub _ _).trans ((H₁ ω).sub (H₂ ω)),
        (Lp.coeFn_sub _ _).trans ((H₃ ω).sub (H₄ ω))⟩⟩
  have hSigma : Measurable (twoLevelSigma M m L c z z') := by
    apply measurable_pi_iff.2
    intro i
    apply measurable_pi_iff.2
    intro j
    obtain ⟨F, _, hF, _, h⟩ := H (Pi.single j 1)
    exact (measurable_pi_apply i).comp
      (measurable_affineSlope_of_l2 z' c F hF _ (fun ω ↦ (h ω).1))
  have hs : Measurable (fun ω : Ω ↦ matVecMul (twoLevelSigma M m L c z z' ω) ξ) :=
    (continuous_id.matrix_mulVec continuous_const).measurable.comp hSigma
  obtain ⟨F, G, hF, hG, hFG⟩ := H ξ
  obtain ⟨Q, DQ, hQ, hDQ, hq⟩ := harmonicCube_measurable_l2_representatives M z' c _ hs
  exact ⟨F - Q, G - DQ, hF.sub hQ, hG.sub hDQ, fun ω ↦
    ⟨(Lp.coeFn_sub _ _).trans ((hFG ω).1.sub (hq ω).1),
      (Lp.coeFn_sub _ _).trans ((hFG ω).2.sub (hq ω).2)⟩⟩

private theorem measurable_vectorAverage_of_l2 {Ω : Type*} [MeasurableSpace Ω]
    {V S : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn V)]
    (hS : @MeasurableSet (Vec d) MeasurableSpace.pi S) (hSV : S ⊆ V)
    (G : Ω → VectorL2 V) (hG : StronglyMeasurable G) (g : Ω → Vec d → Vec d)
    (hg : ∀ ω, (G ω : Vec d → Vec d) =ᵐ[volume.restrict V] g ω) :
    Measurable (fun ω ↦ volumeAverageVec S (g ω)) := by
  apply measurable_pi_iff.2
  intro i
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).compLpL 2
    (volumeMeasureOn V)
  have he (ω : Ω) : volumeAverageVec S (g ω) i =
      (volume S).toReal⁻¹ * scalarL2SetIntegralCLM S hS (L (G ω)) := by
    have h := scalarL2SetIntegralCLM_apply (U := V) S hS (L (G ω))
    change _ = ∫ x, L (G ω) x ∂(volume.restrict V).restrict S at h
    rw [Measure.restrict_restrict hS, Set.inter_eq_left.2 hSV] at h
    apply congrArg ((volume S).toReal⁻¹ * ·)
    refine (integral_congr_ae ?_).trans h.symm
    have hL : (L (G ω) : Vec d → ℝ) =ᵐ[volume.restrict V] fun x ↦ G ω x i :=
      ContinuousLinearMap.coeFn_compLpL _ _
    have hL' : (L (G ω) : Vec d → ℝ) =ᵐ[volume.restrict S] fun x ↦ g ω x i :=
      ae_restrict_of_ae_restrict_of_subset hSV (hL.trans ((hg ω).fun_comp (· i)))
    exact hL'.symm
  simp_rw [he]
  exact (((scalarL2SetIntegralCLM S hS).comp L).continuous.comp_stronglyMeasurable hG).measurable.const_mul _

private theorem measurable_shrinkingLimit_of_l2 {Ω : Type*} [MeasurableSpace Ω]
    {V : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn V)] (hV : IsOpen V)
    (F : Ω → ScalarL2 V) (hF : StronglyMeasurable F) (f : Ω → Vec d → ℝ)
    (hf : ∀ ω, (F ω : Vec d → ℝ) =ᵐ[volume.restrict V] f ω) (x : Vec d) (hx : x ∈ V) :
    Measurable (fun ω ↦ shrinkingAverageLimit (f ω) x) := by
  let B (n : ℕ) := euclideanBall x ((n : ℝ) + 1)⁻¹
  have hB (n : ℕ) : @MeasurableSet (Vec d) MeasurableSpace.pi (B n) :=
    (isOpen_euclideanBall _ _).measurableSet
  let A (n : ℕ) (ω : Ω) := (volume (B n)).toReal⁻¹ * scalarL2SetIntegralCLM (B n) (hB n) (F ω)
  have hA (n : ℕ) : StronglyMeasurable (A n) :=
    (((scalarL2SetIntegralCLM (B n) (hB n)).continuous.comp_stronglyMeasurable hF).measurable.const_mul
      (volume (B n)).toReal⁻¹).stronglyMeasurable
  have hevery : ∀ᶠ n : ℕ in atTop, B n ⊆ V := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV x hx
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr).mono fun n hn ↦ ?_
    exact (euclideanBall_subset_euclideanBall (by positivity)
      (by simpa only [one_div] using hn)).trans
        (fun y hy ↦ hball (euclideanBall_subset_metricBall hr hy))
  have he (ω : Ω) : shrinkingAverageLimit (f ω) x = limUnder atTop (A · ω) := by
    have h : shrinkingBallAverage (f ω) x =ᶠ[atTop] (A · ω) := by
      filter_upwards [hevery] with n hn
      have hB' := scalarL2SetIntegralCLM_apply (U := V) (B n) (hB n) (F ω)
      change _ = ∫ y, F ω y ∂(volume.restrict V).restrict (B n) at hB'
      rw [Measure.restrict_restrict (hB n), Set.inter_eq_left.2 hn] at hB'
      unfold shrinkingBallAverage
      rw [setAverage_eq, smul_eq_mul, measureReal_def]
      apply congrArg ((volume (B n)).toReal⁻¹ * ·)
      have hf' : (F ω : Vec d → ℝ) =ᵐ[volume.restrict (B n)] f ω :=
        ae_restrict_of_ae_restrict_of_subset hn (hf ω)
      exact (integral_congr_ae hf'.symm).trans hB'.symm
    exact congrArg lim (Filter.map_congr h)
  simp_rw [he]
  exact (StronglyMeasurable.limUnder hA).measurable

/-- On nested cubes, the readouts are measurable in the shells. -/
theorem measurable_secondRemainder_readouts (M : ABKModel d) (m L c : ℤ) (z z' : Vec d)
    (hS : cube z (L - 2) ⊆ cube (0 : Vec d) m) (hW : cube z L ⊆ cube (0 : Vec d) m)
    (hV : cube z' c ⊆ cube z L) :
    (∀ ξ : Vec d, Measurable (fun ω ↦ volumeAverageVec (cube z' (c - 2))
      (threeScaleRemainderGrad M m L c z z' ω ξ))) ∧
    ∀ (n : ℤ) (_hn : n + 2 ≤ c) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
      ∀ (obs : Observation d n) (y : Vec d), y ∈ cube z' (c - 2) →
        Measurable (defectObservation M n e' obs m L c z z' y) := by
  let V := cube z' c
  let : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z' c).2.1.measure_lt_top.ne
  have hdom : IsOpen V := (Model.cube_isDomain z' c).1
  constructor
  · intro ξ
    obtain ⟨_, G, _, hG, h⟩ := remainder_measurable_l2_representatives M m L c z z' hS hV hW ξ
    have hsub : cube z' (c - 2) ⊆ V := by
      rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact measurable_vectorAverage_of_l2 (Model.cube_isDomain z' (c - 2)).1.measurableSet
      hsub G hG _ (fun ω ↦ (h ω).2)
  · intro n hn e' he' obs y hy
    apply measurable_pi_iff.2
    intro i
    let ξ : Vec d := Pi.single i 1
    obtain ⟨F, G, hF, hG, h⟩ := remainder_measurable_l2_representatives M m L c z z' hS hV hW ξ
    have hsub := observation_cube_subset hn hy
    cases obs with
    | none =>
      have hsub' : cube y n ⊆ cube y (n + 1) := by
        rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hm := measurable_vectorAverage_of_l2 (Model.cube_isDomain y n).1.measurableSet
        (hsub'.trans hsub) G hG _ (fun ω ↦ (h ω).2)
      change Measurable (fun ω ↦ ∑ j : Fin d, e' j * volumeAverageVec (cube y n)
        (threeScaleRemainderGrad M m L c z z' ω ξ) j)
      exact Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp hm).const_mul (e' j)
    | some rv =>
      obtain ⟨h₁, h₂⟩ := observation_offset_mem (y := y) he' rv
      have H := measurable_shrinkingLimit_of_l2 hdom F hF _ (fun ω ↦ (h ω).1)
      exact ((H _ (hsub h₂)).sub (H _ (hsub h₁))).div_const _

end AZCondensed.Slopes
