module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.coeffField_isUniformlyElliptic
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.TwoLevel.StartupB.Identities
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Cutoff.Limit

/-! # Measurability of the two scalar observations -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Topology

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem startup_coeff_measurable_at (ν : ℝ) (m : ℤ) (x : Vec d) :
    Measurable (fun ω : ℤ → ShellField d ↦ coeffField ν m ω x) := by
  have hc : Measurable (coeffField (d := d) ν m) := by
    apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
    · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val)
      have he : (fun ω : Cutoff.CutoffSample d ↦ coeffField ν m ω.val) =
          Cutoff.coefficientCutoff ν m := funext fun ω ↦ dite_eq_left ω.property
      rw [he]
      exact Cutoff.measurable_coefficientCutoff ν m
    · change Measurable (fun ω : {ω // ω ∈ (Cutoff.lowerTailGoodSet d)ᶜ} ↦ coeffField ν m ω.val)
      have he : (fun ω : {ω // ω ∈ (Cutoff.lowerTailGoodSet d)ᶜ} ↦ coeffField ν m ω.val) =
          fun _ ↦ RegCoeffField.constRegCoeffField (ν • (1 : Mat d)) := by
        funext ω
        exact dite_eq_right ω.property
      rw [he]
      exact measurable_const
  exact measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
    (measurable_apply_entry x i j).comp hc

/-- The zero-trace correction is measurable also for a measurable slope. -/
theorem startup_harmonic_correction_measurable [NeZero d]
    (M : ABKModel d) (m : ℤ) {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U)
    (ξ : (ℤ → ShellField d) → Vec d) (hξ : Measurable ξ) :
    StronglyMeasurable (fun ω : ℤ → ShellField d ↦ solutionZeroTrace U hU (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) (ξ ω) 0) := by
  let a := coeffField (d := d) M.nu m
  let ha (ω : ℤ → ShellField d) := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  have hc (ω : ℤ → ShellField d) := (Model.shell_series_ae M).2 ω m
  exact Model.stronglyMeasurable_solutionZeroTrace_continuous M.nu_pos hU
    (fun ω ↦ a ω) (fun ω ↦ (hc ω).1) (fun ω ↦ (hc ω).2)
    (fun x _ ↦ startup_coeff_measurable_at M.nu m x) ha ξ hξ

private theorem startup_gradient_average_measurable (M : ABKModel d) (z : Vec d) (m : ℤ)
    {S : Set (Vec d)} (hS : MeasurableSet S) (hSU : S ⊆ cube z m) (ξ : Vec d) (i : Fin d) :
    Measurable (fun ω ↦ volumeAverageVec S (harmonicCubeGrad M z m ω ξ) i) := by
  have := neZero_of_model M
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U := ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let D := ZeroTraceSobolev.gradient (U := U)
  let w (ω : ℤ → ShellField d) := solutionZeroTrace U hU (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) ξ 0
  let χ : HilbertVectorL2 U :=
    indicatorConstLp 2 hS (measure_ne_top (volumeMeasureOn U) S) (HilbertVec.ofVec (basisVec i))
  have hd : StronglyMeasurable (fun ω ↦ D (w ω)) :=
    D.continuous.comp_stronglyMeasurable (startup_harmonic_correction_measurable M m hU (fun _ ↦ ξ) measurable_const)
  have he : (fun ω ↦ volumeAverageVec S (harmonicCubeGrad M z m ω ξ) i) =
      fun ω ↦ (volume S).toReal⁻¹ * ((∫ _ in S, ξ i) + inner ℝ χ (D (w ω))) := by
    funext ω
    rw [show inner ℝ χ (D (w ω)) =
        ∫ x in S, inner ℝ (HilbertVec.ofVec (basisVec i)) ((D (w ω)) x)
          ∂volumeMeasureOn U from L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ _ hS _ _]
    change _ = (volume S).toReal⁻¹ * ((∫ _ in S, ξ i) + ∫ x, _ ∂(volume.restrict U).restrict S)
    rw [Measure.restrict_restrict hS, Set.inter_eq_left.2 hSU]
    let : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.2 ((measure_mono hSU).trans_lt hU.2.measure_lt_top).ne
    let G := hilbertVectorL2ToVectorL2 (D (w ω))
    have hg : Integrable (fun x ↦ G x i) (volume.restrict S) :=
      (((memLp_pi_iff.mp (Lp.memLp G)) i).mono_measure (Measure.restrict_mono hSU le_rfl)).integrable one_le_two
    simp only [volumeAverageVec, volumeAverage]
    change (volume S).toReal⁻¹ * (∫ x in S, ξ i + G x i) = _
    rw [integral_add (integrable_const _) hg]
    congr 2
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU (coeFn_hilbertVectorL2ToVectorL2 (D (w ω)))]
      with x hx
    change G x = ((D (w ω)) x).toVec at hx
    rw [hx, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    simp [vecDot, basisVec_apply]
  rw [he]
  exact ((measurable_const.add ((innerSL ℝ χ).continuous.comp_stronglyMeasurable hd).measurable).const_mul _)

private theorem startup_point_value_measurable (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ξ x : Vec d) (hx : x ∈ cube z m) :
    Measurable (fun ω ↦ shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) x) := by
  have := neZero_of_model M
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U := ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let w (ω : ℤ → ShellField d) := solutionZeroTrace U hU (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2) ξ 0
  have hw : StronglyMeasurable (fun ω ↦ ZeroTraceSobolev.toL2 (w ω)) :=
    ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable
      (startup_harmonic_correction_measurable M m hU (fun _ ↦ ξ) measurable_const)
  let r (k : ℕ) := ((k : ℝ) + 1)⁻¹
  let B (k : ℕ) := U ∩ euclideanBall x (r k)
  have hav (k : ℕ) : Measurable (fun ω ↦ volumeAverage (B k) (harmonicCubeFun M z m ω ξ)) := by
    have hB : MeasurableSet (B k) := hU.1.measurableSet.inter (isOpen_euclideanBall x (r k)).measurableSet
    have hBU : B k ⊆ U := Set.inter_subset_left
    let χ : ScalarL2 U := indicatorConstLp 2 hB (measure_ne_top (volumeMeasureOn U) (B k)) 1
    have he : (fun ω ↦ volumeAverage (B k) (harmonicCubeFun M z m ω ξ)) =
        fun ω ↦ (volume (B k)).toReal⁻¹ *
          ((∫ y in B k, vecDot ξ y) + inner ℝ χ (ZeroTraceSobolev.toL2 (w ω))) := by
      funext ω
      rw [show inner ℝ χ (ZeroTraceSobolev.toL2 (w ω)) = ∫ y in B k, ZeroTraceSobolev.toL2 (w ω) y
        ∂volumeMeasureOn U from L2.inner_indicatorConstLp_one hB (measure_ne_top _ _) _]
      change _ = _ * (_ + ∫ y, _ ∂(volume.restrict U).restrict (B k))
      rw [Measure.restrict_restrict hB, Set.inter_eq_left.2 hBU]
      let : IsFiniteMeasure (volume.restrict (B k)) :=
        isFiniteMeasure_restrict.2 ((measure_mono hBU).trans_lt hU.2.measure_lt_top).ne
      unfold volumeAverage
      change _ * (∫ y in B k, vecDot ξ y + ZeroTraceSobolev.toL2 (w ω) y) = _
      rw [integral_add (((vecDot_memLp_cube ξ z m).mono_measure
        (Measure.restrict_mono hBU le_rfl)).integrable one_le_two)
        (((Lp.memLp _).mono_measure (Measure.restrict_mono hBU le_rfl)).integrable one_le_two)]
    rw [he]
    exact (measurable_const.add ((innerSL ℝ χ).continuous.comp_stronglyMeasurable hw).measurable).const_mul _
  have he : (fun ω ↦ shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) x) =
      fun ω ↦ limsup (fun k ↦ volumeAverage (B k) (harmonicCubeFun M z m ω ξ)) atTop := by
    funext ω
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU.1 x hx
    have hsub' : euclideanBall x s ⊆ U := (euclideanBall_subset_metricBall hs).trans hsub
    obtain ⟨hc, hae⟩ := harmonicCubeFun_continuousRepresentative M z m ω ξ
    have hl := tendsto_shrinkingBallAverage hs (hc.mono hsub')
      (ae_restrict_of_ae_restrict_of_subset hsub' hae)
    have hlim : Tendsto (fun k ↦ volumeAverage (B k) (harmonicCubeFun M z m ω ξ)) atTop
        (𝓝 (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) x)) := by
      refine hl.congr' ?_
      have hr : Tendsto r atTop (𝓝 0) := by
        simpa only [r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      filter_upwards [hr.eventually (gt_mem_nhds hs)] with k hk
      have hsmall : euclideanBall x (r k) ⊆ U := by
        intro y hy
        apply hsub'
        change euclideanSqDist y x < (r k) ^ 2 at hy
        change euclideanSqDist y x < s ^ 2
        exact hy.trans_le (pow_le_pow_left₀ (by dsimp [r]; positivity) hk.le 2)
      simp only [B, Set.inter_eq_right.2 hsmall, shrinkingBallAverage, volumeAverage, setAverage_eq,
        smul_eq_mul, Measure.real, r]
    exact hlim.limsup_eq.symm
  rw [he]
  exact Measurable.limsup hav

/-- Each observation vector is measurable when its cell or both increment points
lie inside the solution cube. -/
theorem measurable_startup_observationVector (M : ABKModel d) (n m : ℤ) (z y e' : Vec d)
    (obs : Observation d n)
    (hcell : cube y n ⊆ cube z m)
    (hpoints : ∀ rv, obs = some rv → y + (3 : ℝ) ^ n • rv.val.2 ∈ cube z m ∧
      y + (3 : ℝ) ^ n • rv.val.2 + rv.val.1 • e' ∈ cube z m) :
    Measurable (observationVector M n e' obs z m y) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  cases obs with
  | none =>
    simp only [observationVector, observationValue, vecDot]
    exact Finset.measurable_sum _ fun j _ ↦ (startup_gradient_average_measurable M z m
      (Model.cube_isDomain y n).1.measurableSet hcell (Pi.single i 1) j).const_mul _
  | some rv =>
    obtain ⟨h₁, h₂⟩ := hpoints rv rfl
    simp only [observationVector, observationValue]
    exact ((startup_point_value_measurable M z m _ _ h₂).sub
      (startup_point_value_measurable M z m _ _ h₁)).div_const _

/-- The two observation carriers are measurable on every admissible interior cell. -/
theorem measurable_startup_observation_of_inner (M : ABKModel d) (n m : ℤ)
    (z y e' : Vec d) (obs : Observation d n) (hn : n + 2 ≤ m)
    (hy : y ∈ cube z (m - 2)) (he' : Book.Ch02.vecNorm e' = 1) :
    Measurable (observationVector M n e' obs z m y) := by
  have hsub : cube y (n + 1) ⊆ cube z m := by
    intro x hx
    rw [Prelim.mem_cube_iff_coord] at hx hy ⊢
    intro i
    have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show n ≤ m - 2 by omega)
    have h₁ : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by
      rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
    have h₂ : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
      rw [show m = 2 + (m - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
    linarith only [abs_sub_le (x i) (y i) (z i), hx i, hy i, h₁, h₂, hp,
      (show 0 < (3 : ℝ) ^ (m - 2) by positivity)]
  have hcell : cube y n ⊆ cube y (n + 1) := by
    rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact measurable_startup_observationVector M n m z y e' obs (hcell.trans hsub) (fun rv _ ↦
    let h := startup_observation_points_in_cube n e' he' y rv
    ⟨hsub h.1, hsub h.2⟩)

end AZCondensed.TwoLevel
