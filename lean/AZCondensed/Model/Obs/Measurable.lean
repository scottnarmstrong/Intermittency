module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.neZero_of_model
public import AZCondensed.Model.Basic.Domains
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import AZCondensed.Model.Obs.Geometry
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Solution.InteriorRepresentative
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average

/-! # Measurability of cell and increment observations.

The integrals of the correction and its weak gradient against indicators are
continuous linear functionals. Evaluation of the continuous representative uses
the limit of interior ball averages.
Adapted from `AnomalousScaling/Ext/Increment/Measurable.lean`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise RealInnerProductSpace Matrix.Norms.Elementwise Topology

namespace AZCondensed.Model

variable {d : ℕ}

theorem observation_cube_subset {n m : ℤ} {y z : Vec d}
    (hm : n + 2 ≤ m) (hy : y ∈ cube z (m - 2)) : cube y n ⊆ cube z m := by
  intro x hx
  rw [Prelim.mem_cube_iff_coord] at hx hy ⊢
  have hn : (3 : ℝ) ^ n ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have he : (3 : ℝ) ^ m = 3 ^ (m - 2) * 9 := by
    rw [show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hp : (0 : ℝ) < 3 ^ (m - 2) := by positivity
  intro i
  calc
    |x i - z i| = |(x i - y i) + (y i - z i)| := by congr 1; ring
    _ ≤ |x i - y i| + |y i - z i| := abs_add_le _ _
    _ < (1 / 2) * (3 : ℝ) ^ m := by linarith only [hx i, hy i, hn, he, hp]

private theorem measurable_observation_gradient {Ω : Type*} [MeasurableSpace Ω]
    {U S : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn U)]
    (hS : MeasurableSet S) (hSU : S ⊆ U) {w : Ω → ZeroTraceSobolev U}
    (hw : StronglyMeasurable w) (ξ e' : Vec d) :
    Measurable fun ω ↦ vecDot e' (volumeAverageVec S
      (fun x ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω)) x)) := by
  have hm (i : Fin d) : Measurable fun ω ↦ volumeAverageVec S
      (fun x ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω)) x) i := by
    let D := ZeroTraceSobolev.gradient (U := U)
    let χ : HilbertVectorL2 U :=
      indicatorConstLp 2 hS (measure_ne_top (volumeMeasureOn U) S) (HilbertVec.ofVec (basisVec i))
    let X : HilbertVectorL2 U := Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec ξ)
    have hEq (ω : Ω) : volumeAverageVec S (fun x ↦ ξ + hilbertVectorL2ToVectorL2 (D (w ω)) x) i =
        (volume S).toReal⁻¹ * inner ℝ χ (X + D (w ω)) := by
      rw [show inner ℝ χ (X + D (w ω)) =
          ∫ x in S, inner ℝ (HilbertVec.ofVec (basisVec i)) ((X + D (w ω)) x)
            ∂volumeMeasureOn U from L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ _ hS _ _]
      change _ = (volume S).toReal⁻¹ * ∫ x, _ ∂(volume.restrict U).restrict S
      rw [Measure.restrict_restrict hS, Set.inter_eq_left.2 hSU]
      unfold volumeAverageVec volumeAverage
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU (Lp.coeFn_add X (D (w ω))),
        ae_restrict_of_ae_restrict_of_subset hSU (Lp.coeFn_const (p := 2)
          (μ := volumeMeasureOn U) (HilbertVec.ofVec ξ)),
        ae_restrict_of_ae_restrict_of_subset hSU (coeFn_hilbertVectorL2ToVectorL2 (D (w ω)))]
        with x ha hb hc
      change (X + D (w ω)) x = X x + D (w ω) x at ha
      rw [ha, show X x = HilbertVec.ofVec ξ from hb, hc, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
      simp [vecDot, basisVec_apply]
    rw [funext hEq]
    exact ((innerSL ℝ χ).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_const.add (D.continuous.comp_stronglyMeasurable hw))).measurable.const_mul _
  exact Finset.measurable_sum _ fun i _ ↦ (hm i).const_mul (e' i)

theorem measurable_cellObservationVector_from_correction {n m : ℤ}
    (M : ABKModel d) (z y e' : Vec d) (hsub : cube y n ⊆ cube z m)
    (s : MeasurableSpace (ℤ → ShellField d))
    (hw : haveI := neZero_of_model M
      ∀ ξ : Vec d, @StronglyMeasurable _ _ _ s (fun ω : ℤ → ShellField d ↦
        solutionZeroTrace (cube z m) ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0)) :
    Measurable[s] (observationVector M n e' none z m y) := by
  let _ : MeasurableSpace (ℤ → ShellField d) := s
  have : IsFiniteMeasure (volumeMeasureOn (cube z m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain z m).2.1.measure_lt_top.ne
  apply Measurable.of_eval
  intro i
  exact measurable_observation_gradient (cube_isDomain y n).1.measurableSet hsub
    (hw (Pi.single i 1)) (Pi.single i 1) e'

private theorem measurable_observation_point (M : ABKModel d) (z : Vec d) (m : ℤ) (ξ : Vec d)
    (s : MeasurableSpace (ℤ → ShellField d))
    (hw : haveI := neZero_of_model M
      @StronglyMeasurable _ _ _ s (fun ω : ℤ → ShellField d ↦
        solutionZeroTrace (cube z m) ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0))
    {x : Vec d} (hx : x ∈ cube z m) :
    Measurable[s] (fun ω ↦ shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) x) := by
  let _ : MeasurableSpace (ℤ → ShellField d) := s
  let _ := neZero_of_model M
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U := ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
  let w (ω : ℤ → ShellField d) : ZeroTraceSobolev U :=
    solutionZeroTrace U hU (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) ξ 0
  have : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU.1 x hx
  let r (k : ℕ) := ((k : ℝ) + 1)⁻¹
  let T (k : ℕ) := U ∩ euclideanBall x (r k)
  let A (k : ℕ) (ω : ℤ → ShellField d) := volumeAverage (T k) (harmonicCubeFun M z m ω ξ)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  refine measurable_of_tendsto_metrizable (f := A) (fun k ↦ ?_) (tendsto_pi_nhds.2 fun (ω : ℤ → ShellField d) ↦ ?_)
  · have hT : MeasurableSet (T k) := hU.1.measurableSet.inter (isOpen_euclideanBall x (r k)).measurableSet
    let χ : ScalarL2 U := indicatorConstLp 2 hT (measure_ne_top (volumeMeasureOn U) (T k)) 1
    have hξ : IntegrableOn (fun y ↦ vecDot ξ y) (T k) := by
      have hc : Continuous (fun y : Vec d ↦ vecDot ξ y) :=
        continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
      exact (hc.continuousOn.integrableOn_compact hU.2.isCompact_closure).mono_set
        (Set.inter_subset_left.trans subset_closure)
    have he (ω : ℤ → ShellField d) : A k ω =
        (volume (T k)).toReal⁻¹ * ((∫ y in T k, vecDot ξ y) + inner ℝ χ (ZeroTraceSobolev.toL2 (w ω))) := by
      rw [show inner ℝ χ (ZeroTraceSobolev.toL2 (w ω)) =
        ∫ y in T k, ZeroTraceSobolev.toL2 (w ω) y ∂volumeMeasureOn U from
          L2.inner_indicatorConstLp_one hT (measure_ne_top _ _) _]
      change _ = _ * (_ + ∫ y, _ ∂(volume.restrict U).restrict (T k))
      rw [Measure.restrict_restrict hT, Set.inter_eq_left.2 Set.inter_subset_left]
      exact congrArg ((volume (T k)).toReal⁻¹ * ·) (integral_add hξ
        (IntegrableOn.mono_set ((Lp.memLp (ZeroTraceSobolev.toL2 (w ω))).integrable one_le_two)
          Set.inter_subset_left))
    rw [funext he]
    exact (((innerSL ℝ χ).continuous.comp_stronglyMeasurable
      (ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hw)).measurable.const_add _).const_mul _
  · let v := shrinkingAverageLimit (harmonicCubeFun M z m ω ξ)
    have hsub' : euclideanBall x δ ⊆ U := fun y hy ↦ hsub (euclideanBall_subset_metricBall hδ hy)
    have hv := harmonicCubeFun_continuousRepresentative M z m ω ξ
    refine (tendsto_shrinkingBallAverage hδ (hv.1.mono hsub')
      (ae_restrict_of_ae_restrict_of_subset hsub' hv.2)).congr' ?_
    filter_upwards [hr.eventually (gt_mem_nhds hδ)] with k hk
    have hS : euclideanBall x (r k) ⊆ U :=
      (euclideanBall_subset_euclideanBall (by positivity) hk).trans hsub'
    simp only [A, T, Set.inter_eq_right.2 hS, volumeAverage, shrinkingBallAverage, r,
      setAverage_eq, smul_eq_mul, Measure.real]

private theorem measurable_observation_increment_eval {Ω V X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V] [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace.MetrizableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (u : Ω → X → ℝ) (hc : ∀ ω, Continuous (u ω))
    (hm : ∀ x, Measurable (fun ω ↦ u ω x))
    (f₀ f₁ : V → X) (h₀ : Measurable f₀) (h₁ : Measurable f₁) (r : ℝ) :
    Measurable (fun t : Ω × V ↦ (u t.1 (f₁ t.2) - u t.1 (f₀ t.2)) / r) := by
  have hJ : Measurable (fun t : X × Ω ↦ u t.2 t.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun x ω ↦ u ω x) hc hm
  have h (f : V → X) (hf : Measurable f) :
      Measurable (fun t : Ω × V ↦ u t.1 (f t.2)) :=
    hJ.comp ((hf.comp measurable_snd).prodMk measurable_fst)
  exact ((h f₁ h₁).sub (h f₀ h₀)).div_const r

private theorem measurable_incrementObservationVector_from_correction (M : ABKModel d)
    (n m : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (he : Book.Ch02.vecNorm e' = 1) (r : ℝ)
    (hr : (3 : ℝ) ^ (n - 2) < r) (hr' : r ≤ (3 : ℝ) ^ (n - 1))
    (s : MeasurableSpace (ℤ → ShellField d))
    (hw : haveI := neZero_of_model M
      ∀ ξ : Vec d, @StronglyMeasurable _ _ _ s (fun ω : ℤ → ShellField d ↦
        solutionZeroTrace (cube z m) ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0)) :
    Measurable[s.prod inferInstance]
      (fun t : (ℤ → ShellField d) × cube (0 : Vec d) 0 ↦
        observationVector M n e' (some ⟨(r, t.2.val), hr, hr', t.2.property⟩) z m y t.1) := by
  let _ : MeasurableSpace (ℤ → ShellField d) := s
  have hsub : cube z (m - 1) ⊆ cube z m := by
    rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  let x₀ (v : cube (0 : Vec d) 0) := y + (3 : ℝ) ^ n • v.val
  let x₁ (v : cube (0 : Vec d) 0) := x₀ v + r • e'
  have hx (v : cube (0 : Vec d) 0) : x₀ v ∈ cube z m ∧ x₁ v ∈ cube z m := by
    obtain ⟨hK, -, h₀, h₁⟩ := observationWindow_geometry n m z y e' v.val r hm hz hy hyz he hr hr' v.property
    exact ⟨hsub (hK h₀), hsub (hK h₁)⟩
  let f₀ (v : cube (0 : Vec d) 0) : cube z m := ⟨x₀ v, (hx v).1⟩
  let f₁ (v : cube (0 : Vec d) 0) : cube z m := ⟨x₁ v, (hx v).2⟩
  have hc : Continuous x₀ := continuous_const.add
    (continuous_subtype_val.const_smul ((3 : ℝ) ^ n) :
      Continuous (fun v : cube (0 : Vec d) 0 ↦ (3 : ℝ) ^ n • (v.val : Vec d)))
  have hm₀ : Measurable f₀ := hc.subtype_mk _ |>.measurable
  have hm₁ : Measurable f₁ := (hc.add continuous_const).subtype_mk _ |>.measurable
  apply Measurable.of_eval
  intro i
  let ξ := (Pi.single i 1 : Vec d)
  let u (ω : ℤ → ShellField d) (x : cube z m) :=
    shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) x.val
  change Measurable (fun t : (ℤ → ShellField d) × cube (0 : Vec d) 0 ↦
    (u t.1 (f₁ t.2) - u t.1 (f₀ t.2)) / r)
  apply measurable_observation_increment_eval u _ _ f₀ f₁ hm₀ hm₁ r
  · exact fun ω ↦ continuousOn_iff_continuous_domRestrict.1
      (harmonicCubeFun_continuousRepresentative M z m ω ξ).1
  · exact fun x ↦ measurable_observation_point M z m ξ s (hw ξ) x.property

/-- Lemma 3.5 (measurable vectors). The observation vectors are measurable in the restricted shells
through scale `m`, with ambient null events adjoined as in Lemma 3.4, and jointly with the offset. -/
theorem observationVectors_measurable_of_inputs (M : ABKModel d)
    (l_meas_joint_fields : ∀ (z : Vec d) (m : ℤ),
      let s := (⨆ k ≤ m, ⨆ x ∈ cube z m, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance)
        ⊔ MeasurableSpace.generateFrom {S | M.P.toMeasure S = 0}
      haveI := neZero_of_model M
      ∀ ξ : Vec d, @StronglyMeasurable _ _ _ s (fun ω : ℤ → ShellField d ↦
        solutionZeroTrace (cube z m) ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0))
    (n m : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) :
    let s := (⨆ k ≤ m, ⨆ x ∈ cube z m, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance)
      ⊔ MeasurableSpace.generateFrom {S | M.P.toMeasure S = 0}
    Measurable[s] (observationVector M n e' none z m y) ∧
    ∀ (_he : Book.Ch02.vecNorm e' = 1) (r : ℝ)
      (hr : (3 : ℝ) ^ (n - 2) < r) (hr' : r ≤ (3 : ℝ) ^ (n - 1)),
      Measurable[s.prod inferInstance]
        (fun t : (ℤ → ShellField d) × cube (0 : Vec d) 0 ↦
          observationVector M n e' (some ⟨(r, t.2.val), hr, hr', t.2.property⟩) z m y t.1) := by
  intro s
  refine ⟨measurable_cellObservationVector_from_correction M z y e'
    (observation_cube_subset hm hyz) s (l_meas_joint_fields z m), ?_⟩
  intro he r hr hr'
  exact measurable_incrementObservationVector_from_correction M n m z y e' hm hz hy hyz
    he r hr hr' s (l_meas_joint_fields z m)

end AZCondensed.Model
