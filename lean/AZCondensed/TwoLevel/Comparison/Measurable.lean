module

public import AZCondensed.TwoLevel.Comparison.ResidualData
public import AZCondensed.TwoLevel.Comparison.Slope
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Model.Series.Dirichlet
import AZCondensed.Model.Solution.SlopeLinearity
import Algsuperdiff.Section3.Provider.Stream.IncrementLaw
import Algsuperdiff.Section3.Provider.Stream.ShellSum
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Prelim.AffineFit.Residual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.Topology.Bases
import Homogenization.Sobolev.MatchedPair.Core
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue

/-! # Measurability of the two-level oscillation and slope -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem comparison_measurable_of_edist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → E} (hf : ∀ a : E, Measurable (fun ω ↦ edist (f ω) a)) : Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  let balls := {B : Set E | ∃ a : E, ∃ r : ℝ, B = Metric.ball a r ∧ B ⊆ U}
  have hcover : ⋃₀ balls = U := by
    ext x
    constructor
    · rintro ⟨B, ⟨a, r, rfl, hs⟩, hx⟩
      exact hs hx
    · intro hx
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x hx
      exact ⟨Metric.ball x r, ⟨x, r, rfl, hsub⟩, Metric.mem_ball_self hr⟩
  obtain ⟨T, hT, hTB, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable balls (by
    rintro B ⟨a, r, rfl, -⟩
    exact Metric.isOpen_ball)
  rw [← hcover, ← hTU, Set.sUnion_eq_biUnion, Set.preimage_iUnion]
  simp_rw [Set.preimage_iUnion]
  apply MeasurableSet.biUnion hT
  intro B hB
  obtain ⟨a, r, rfl, -⟩ := hTB hB
  change MeasurableSet {ω | dist (f ω) a < r}
  have hd : Measurable (fun ω ↦ dist (f ω) a) := by
    simpa only [edist_dist, ENNReal.toReal_ofReal (dist_nonneg)] using (hf a).ennreal_toReal
  exact measurableSet_lt hd measurable_const

private theorem comparison_vectorLp_measurable {Ω : Type*} [MeasurableSpace Ω]
    {Q : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn Q)] [IsSeparable (volumeMeasureOn Q)]
    (K : Ω → Vec d → Vec d) (hf : ∀ ω, MemVectorL2 Q (K ω))
    (hj : Measurable (fun x : Ω × Vec d ↦ K x.1 x.2)) :
    StronglyMeasurable (fun ω ↦ (hf ω).toLp (K ω)) := by
  let μ := volumeMeasureOn Q
  borelize (↥(Lp (Vec d) 2 μ))
  apply Measurable.stronglyMeasurable
  apply comparison_measurable_of_edist
  intro b
  have he (ω : Ω) : edist ((hf ω).toLp (K ω)) b =
      (∫⁻ x, ‖K ω x - b x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    calc
      _ = eLpNorm (K ω - (b : Vec d → Vec d)) 2 μ := by
        rw [Lp.edist_def]
        exact eLpNorm_congr_ae ((hf ω).coeFn_toLp.sub Filter.EventuallyEq.rfl)
      _ = _ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          ((hf ω).sub (Lp.memLp b)).aestronglyMeasurable]
        norm_num [μ]
  simp_rw [he]
  exact ((hj.sub ((Lp.stronglyMeasurable b).measurable.comp measurable_snd)).enorm.pow_const _).lintegral_prod_right'
    |>.pow_const _

private theorem comparison_shell_entry_measurable (k : ℤ) (i j : Fin d) :
    Measurable (fun x : (ℤ → ShellField d) × Vec d ↦ x.1 k x.2 i j) := by
  have hc (v : ShellField d) : Continuous (fun x : Vec d ↦ v x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp v.1.1.continuous)
  have he : Measurable (fun x : Vec d × ShellField d ↦ x.2 x.1 i j) :=
    measurable_uncurry_of_continuous_of_measurable hc (fun x ↦ ShellField.measurable_eval_entry x i j)
  exact he.comp (measurable_snd.prodMk ((ShellField.measurable_shellCoordinate k).comp measurable_fst))

private theorem finiteShellForcing_measurable (L m : ℤ) (ξ : Vec d) :
    Measurable (fun x : (ℤ → ShellField d) × Vec d ↦ matVecMul (Cutoff.finiteShellIncrement x.1 L m x.2) ξ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  change Measurable (fun x : (ℤ → ShellField d) × Vec d ↦
    ∑ j : Fin d, Cutoff.finiteShellIncrement x.1 L m x.2 i j * ξ j)
  simp_rw [Cutoff.finiteShellIncrement_apply_entry]
  exact Finset.measurable_sum _ fun j _ ↦
    (Finset.measurable_sum _ fun k _ ↦ comparison_shell_entry_measurable k i j).mul_const _

private theorem freshCorrection_value_measurable (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ)
    (ξ : Vec d) :
    StronglyMeasurable (fun ω ↦ (freshSolutionZeroTrace M z m g ω ξ).toL2) := by
  have := neZero_of_model M
  let Q := cube z m
  let hQ : IsOpen Q ∧ Bornology.IsBounded Q := ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn Q) := isFiniteMeasure_restrict.2 hQ.2.measure_lt_top.ne
  let L : ℤ := m - g
  let σ := sigmaBar M L
  let a : CoeffField d := fun _ ↦ σ • (1 : Mat d)
  let ha : IsUniformlyElliptic Q a :=
    Prelim.scalarIdentity_isUniformlyElliptic (Annealed.sigmaBar M L).2 Q
  let a' : Lp (Mat d) 2 (volumeMeasureOn Q) := Lp.const 2 (volumeMeasureOn Q) (σ • (1 : Mat d))
  have he : a' =ᵐ[volumeMeasureOn Q] a := Lp.coeFn_const ..
  have ha' : IsUniformlyElliptic Q a' := by
    refine ⟨fun i j ↦ MemLp.ae_eq (he.symm.mono fun x hx ↦ congrFun (congrFun hx i) j) (ha.1 i j), ?_⟩
    obtain ⟨α, hα, H⟩ := ha.2
    exact ⟨α, hα, by
      filter_upwards [he, H] with x hx h
      simpa only [hx] using h⟩
  let F (ω : ℤ → ShellField d) := (Prelim.memLp_finiteShellForcing_cube z m L ω ξ).toLp _
  let : IsSeparable (volumeMeasureOn Q) := inferInstance
  have hF : StronglyMeasurable F :=
    comparison_vectorLp_measurable (fun ω x ↦ matVecMul (Cutoff.finiteShellIncrement ω L m x) ξ)
      (fun ω ↦ Prelim.memLp_finiteShellForcing_cube z m L ω ξ) (finiteShellForcing_measurable L m ξ)
  have hw (ω : ℤ → ShellField d) : freshSolutionZeroTrace M z m g ω ξ =
      solutionZeroTrace Q hQ a' ha' ξ (F ω) := by
    have h₁ : freshSolutionZeroTrace M z m g ω ξ = solutionZeroTrace Q hQ a ha ξ (F ω) := by
      let f : Vec d → Vec d := fun x ↦ matVecMul (ShellField.sum (Finset.Ioc L m) ω x) ξ
      have hforce (hf : MemVectorL2 Q f) : hf.toLp f = F ω := by
        refine MemLp.toLp_congr (μ := volumeMeasureOn Q) hf _ (ae_of_all _ fun x ↦ ?_)
        change matVecMul (ShellField.sum (Finset.Ioc L m) ω x) ξ =
          matVecMul (Cutoff.finiteShellIncrement ω L m x) ξ
        congr 1
        rw [ShellField.sum_apply, Cutoff.finiteShellIncrement_apply]
        exact Finset.sum_congr rfl fun k _ ↦ rfl
      unfold freshSolutionZeroTrace
      dsimp only
      rw [hforce]
    rw [h₁]
    apply (eq_solution_iff Q hQ a' ha' ξ (F ω) _).2
    intro v
    rw [← (eq_solution_iff Q hQ a ha ξ (F ω) _).1 rfl v]
    exact integral_congr_ae (he.mono fun x hx ↦ by simp only [hx])
  let D (ω : ℤ → ShellField d) : Model.DirichletData Q := (ξ, F ω, ⟨a', ha'⟩)
  borelize (↥(Lp (Vec d) 2 (volumeMeasureOn Q)))
  borelize (↥(Lp (Mat d) 2 (volumeMeasureOn Q)))
  have hD : @Measurable _ _ _ (borel _) D := by
    rw [← BorelSpace.measurable_eq]
    exact measurable_const.prodMk (hF.measurable.prodMk measurable_const)
  let P := fun ω ↦ (Model.solutionH1Graph hQ (D ω)).1.1
  have hP : StronglyMeasurable P := by
    have h := (Model.dirichlet_map_borel hQ).2.comp hD
    let : MeasurableSpace (h1GraphClosedSubmodule (U := Q)) := borel _
    let : BorelSpace (h1GraphClosedSubmodule (U := Q)) := ⟨rfl⟩
    exact continuous_fst.comp_stronglyMeasurable
      (continuous_subtype_val.comp_stronglyMeasurable h.stronglyMeasurable)
  have hP' (ω : ℤ → ShellField d) : (freshSolutionZeroTrace M z m g ω ξ).toL2 =
      P ω - (Model.dirichletAffine hQ ξ).toScalarL2 := by
    rw [hw]
    change _ = _ + _ - _
    exact (add_sub_cancel_left _ _).symm
  simp_rw [hP']
  change StronglyMeasurable (P - fun _ ↦ (Model.dirichletAffine hQ ξ).toScalarL2)
  exact hP.sub stronglyMeasurable_const

private theorem harmonicCorrection_value_aestronglyMeasurable (M : ABKModel d) (z : Vec d) (m : ℤ)
    (η : (ℤ → ShellField d) → Vec d) (hη : AEMeasurable η M.P.toMeasure) :
    haveI := neZero_of_model M
    let Q := cube z m
    let hQ : IsOpen Q ∧ Bornology.IsBounded Q := ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
    AEStronglyMeasurable (fun ω ↦ (solutionZeroTrace Q hQ (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω hQ.2) (η ω) 0).toL2) M.P.toMeasure := by
  intro Q hQ
  have := neZero_of_model M
  let : IsFiniteMeasure (volumeMeasureOn Q) := isFiniteMeasure_restrict.2 hQ.2.measure_lt_top.ne
  have hc (ω : ℤ → ShellField d) := (Model.shell_series_ae M).2 ω m
  have hcoeff : Measurable (coeffField (d := d) M.nu m) := by
    apply measurable_of_restrict_of_restrict_compl (Cutoff.measurableSet_lowerTailGoodSet d)
    · change Measurable (fun ω : Cutoff.CutoffSample d ↦ coeffField M.nu m ω.val)
      have he : (fun ω : Cutoff.CutoffSample d ↦ coeffField M.nu m ω.val) =
          Cutoff.coefficientCutoff M.nu m := funext fun ω ↦ dite_eq_left ω.property
      rw [he]
      exact Cutoff.measurable_coefficientCutoff M.nu m
    · change Measurable (fun ω : {ω // ω ∈ (Cutoff.lowerTailGoodSet d)ᶜ} ↦ coeffField M.nu m ω.val)
      have he : (fun ω : {ω // ω ∈ (Cutoff.lowerTailGoodSet d)ᶜ} ↦ coeffField M.nu m ω.val) =
          fun _ ↦ RegCoeffField.constRegCoeffField (M.nu • (1 : Mat d)) := by
        funext ω
        exact dite_eq_right ω.property
      rw [he]
      exact measurable_const
  have hm (x : Vec d) : Measurable (fun ω ↦ coeffField M.nu m ω x) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
      (measurable_apply_entry x i j).comp hcoeff
  have hw := Model.stronglyMeasurable_solutionZeroTrace_continuous M.nu_pos hQ (fun ω x ↦ coeffField M.nu m ω x)
    (fun ω ↦ (hc ω).1) (fun ω ↦ (hc ω).2) (fun x _ ↦ hm x)
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos m ω hQ.2) (hη.mk η) hη.measurable_mk
  refine (ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hw).aestronglyMeasurable.congr ?_
  filter_upwards [hη.ae_eq_mk] with ω hω
  rw [hω]

private theorem freshComparison_value_aestronglyMeasurable (M : ABKModel d)
    (z : Vec d) (m L : ℤ) (η : (ℤ → ShellField d) → Vec d) (hη : AEMeasurable η M.P.toMeasure)
    (ξ : Vec d) :
    AEStronglyMeasurable (fun ω ↦ (freshComparisonH1 M z m L ω (η ω) ξ).toScalarL2) M.P.toMeasure := by
  let := neZero_of_model M
  let Q := cube z m
  let hQ : IsOpen Q ∧ Bornology.IsBounded Q := ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn Q) := isFiniteMeasure_restrict.2 hQ.2.measure_lt_top.ne
  have he (ω : ℤ → ShellField d) : (freshComparisonH1 M z m L ω (η ω) ξ).toScalarL2 =
      (solutionZeroTrace Q hQ (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω hQ.2) (η ω) 0).toL2 -
      (freshSolutionZeroTrace M z m (m - L).toNat ω ξ).toL2 := by
    unfold freshComparisonH1
    rw [Homogenization.toScalarL2_sub]
    congr 1 <;> apply Lp.ext
    · exact (H1Function.coeFn_toScalarL2 _)
    · exact (H1Function.coeFn_toScalarL2 _)
  simp_rw [he]
  exact (harmonicCorrection_value_aestronglyMeasurable M z m η hη).sub
    ((freshCorrection_value_measurable M z m (m - L).toNat ξ).aestronglyMeasurable)

private noncomputable def castScalarLp {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : μ = ν) (f : Lp ℝ 2 μ) : Lp ℝ 2 ν := h ▸ f

private theorem castScalarLp_continuous {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : μ = ν) : Continuous (castScalarLp h) := by subst ν; exact continuous_id

private theorem castScalarLp_coeFn {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : μ = ν) (f : Lp ℝ 2 μ) : (castScalarLp h f : X → ℝ) =ᵐ[ν] f := by
  subst ν
  rfl

private theorem restrict_value_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U V : Set (Vec d)} (hV : IsOpen V) (hVU : V ⊆ U)
    (u : Ω → H1Function U) (hu : AEStronglyMeasurable (fun ω ↦ (u ω).toScalarL2) μ) :
    AEStronglyMeasurable (fun ω ↦ ((u ω).restrict hV hVU).toScalarL2) μ := by
  let R := LpToLpRestrictCLM (Vec d) ℝ ℝ (volumeMeasureOn U) 2 V
  have hr : (volumeMeasureOn U).restrict V = volumeMeasureOn V := by
    rw [volumeMeasureOn, Measure.restrict_restrict hV.measurableSet, Set.inter_eq_left.2 hVU]
  have he (ω : Ω) : castScalarLp hr (R (u ω).toScalarL2) = ((u ω).restrict hV hVU).toScalarL2 := by
    apply Lp.ext
    have hR : (R (u ω).toScalarL2 : Vec d → ℝ) =ᵐ[volumeMeasureOn V] (u ω).toScalarL2 := by
      rw [← hr]
      exact LpToLpRestrictCLM_coeFn ℝ V (u ω).toScalarL2
    have heU : (u ω).toScalarL2 =ᵐ[volumeMeasureOn V] (u ω).toFun :=
      ae_restrict_of_ae_restrict_of_subset hVU (u ω).coeFn_toScalarL2
    have heV : (u ω).toFun =ᵐ[volumeMeasureOn V] ((u ω).restrict hV hVU).toScalarL2 :=
      Filter.EventuallyEq.symm ((u ω).restrict hV hVU).coeFn_toScalarL2
    exact (castScalarLp_coeFn hr _).trans (hR.trans (heU.trans heV))
  simp_rw [← he]
  exact (castScalarLp_continuous hr).comp_aestronglyMeasurable (R.continuous.comp_aestronglyMeasurable hu)

/-- The two-level residual viewed in scalar (L^2) on the middle cube. -/
private theorem twoLevelResidual_value_aestronglyMeasurable (M : ABKModel d) (m L c : ℤ) (z : Vec d)
    (hS : cube z L ⊆ cube (0 : Vec d) m) (ξ : Vec d)
    (hη : AEMeasurable (fun ω ↦ matVecMul (freshPairMatrix M 0 z m L ω) ξ) M.P.toMeasure) :
    AEStronglyMeasurable (fun ω ↦ (twoLevelResidualH1 M m L c z hS ω ξ).toScalarL2) M.P.toMeasure := by
  unfold twoLevelResidualH1
  simp_rw [Homogenization.toScalarL2_sub]
  exact (restrict_value_aestronglyMeasurable (Model.cube_isDomain z L).1 hS _
    (freshComparison_value_aestronglyMeasurable M 0 m c (fun _ ↦ ξ) aemeasurable_const ξ)).sub
    (freshComparison_value_aestronglyMeasurable M z L c _ hη ξ)

/-- The oscillation of the comparison residual is an a.e.-measurable scalar. -/
theorem twoLevel_oscillation_aemeasurable (M : ABKModel d) (m L c : ℤ) (z : Vec d)
    (hS : cube z L ⊆ cube (0 : Vec d) m) (ξ : Vec d)
    (hη : AEMeasurable (fun ω ↦ matVecMul (freshPairMatrix M 0 z m L ω) ξ) M.P.toMeasure) :
    AEMeasurable (fun ω ↦ oscillationScaled L (cube z L)
      (twoLevelDifference M m L z ω ξ - twoLevelFreshDifference M m L c z ω ξ)) M.P.toMeasure := by
  let V := cube z L
  let W := fun ω ↦ twoLevelResidualH1 M m L c z hS ω ξ
  let : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z L).2.1.measure_lt_top.ne
  have he (ω : ℤ → ShellField d) : oscillationScaled L V (W ω).toFun =
      (3 : ℝ) ^ (-L) * (Real.sqrt (volume V).toReal⁻¹ *
        ‖subAverageValueCLM (U := V) (W ω).toScalarL2‖) := by
    unfold oscillationScaled
    rw [← (W ω).toScalarL2_subAverage_eq_subAverageValueCLM]
    congr 1
    let P := (W ω).subAverage
    change normalizedL2On V P.toFun = _
    have hnorm : ‖P.toScalarL2‖ ^ 2 = ∫ y in V, P.toFun y ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [P.coeFn_toScalarL2] with y hy
      rw [hy, RCLike.inner_apply, RCLike.conj_to_real]
      ring
    unfold normalizedL2On volumeAverage
    rw [← hnorm, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have he' (ω : ℤ → ShellField d) :
      oscillationScaled L (cube z L) (twoLevelDifference M m L z ω ξ - twoLevelFreshDifference M m L c z ω ξ) =
        (3 : ℝ) ^ (-L) * (Real.sqrt (volume V).toReal⁻¹ *
          ‖subAverageValueCLM (U := V) (W ω).toScalarL2‖) := by
    rw [← twoLevelResidualH1_toFun M m L c z hS]
    exact he ω
  simp_rw [he']
  exact (((subAverageValueCLM (U := V)).continuous.comp_aestronglyMeasurable
    (twoLevelResidual_value_aestronglyMeasurable M m L c z hS ξ hη)).norm.aemeasurable.const_mul _).const_mul _

/-- The directional affine slope of the two-level residual is a.e. measurable. -/
theorem twoLevel_direction_aemeasurable (M : ABKModel d) (m L c : ℤ) (z x : Vec d)
    (hS : cube z L ⊆ cube (0 : Vec d) m) (hx : cube x c ⊆ cube z L) (ξ : Vec d)
    (hη : AEMeasurable (fun ω ↦ matVecMul (freshPairMatrix M 0 z m L ω) ξ) M.P.toMeasure) :
    AEMeasurable (fun ω ↦ matVecMul (twoLevelSigma M m L c z x ω - twoLevelSigmaLin M m L c z x ω) ξ)
      M.P.toMeasure := by
  let V := cube x c
  let hV : IsOpen V := (Model.cube_isDomain x c).1
  let W := fun ω ↦ (twoLevelResidualH1 M m L c z hS ω ξ).restrict hV hx
  let : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain x c).2.1.measure_lt_top.ne
  have hm := restrict_value_aestronglyMeasurable hV hx _
    (twoLevelResidual_value_aestronglyMeasurable M m L c z hS ξ hη)
  have he (ω : ℤ → ShellField d) :
      matVecMul (twoLevelSigma M m L c z x ω - twoLevelSigmaLin M m L c z x ω) ξ =
        affineSlope x c (W ω).toFun := by
    rw [twoLevel_slope_error_mulVec M m L c z x hS hx, ← twoLevelResidualH1_toFun M m L c z hS]
    rfl
  simp_rw [he]
  refine aemeasurable_pi_iff.2 fun j ↦ ?_
  have hmem : MemL2On V (fun y : Vec d ↦ y j - x j) := by
    have hlin : (fun y : Vec d ↦ y j) = fun y ↦ vecDot (Pi.single j 1) y := by
      funext y
      simp [vecDot, Pi.single_apply, Finset.sum_ite_eq']
    have hi : MemL2On V (fun y : Vec d ↦ y j) := by
      rw [hlin]
      exact vecDot_memLp_cube _ _ _
    exact hi.sub (memLp_const (x j))
  let t : ScalarL2 V := hmem.toLp _
  have hread (ω : ℤ → ShellField d) : affineSlope x c (W ω).toFun j =
      (12 * (3 : ℝ) ^ (-2 * c)) * ((volume V).toReal⁻¹ *
        inner ℝ (W ω).toScalarL2 t) := by
    unfold affineSlope volumeAverageVec volumeAverage
    change (12 * (3 : ℝ) ^ (-2 * c)) * ((volume V).toReal⁻¹ *
      ∫ y in V, W ω y * (y j - x j)) = _
    rw [L2.inner_def]
    congr 2
    apply integral_congr_ae
    filter_upwards [(W ω).coeFn_toScalarL2, hmem.coeFn_toLp] with y hy ht
    rw [show t y = _ from ht, hy, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  simp_rw [hread]
  exact ((continuous_id.inner continuous_const).comp_aestronglyMeasurable hm).aemeasurable.const_mul _
    |>.const_mul _

end AZCondensed.TwoLevel
