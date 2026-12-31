module

public import SpontaneousStochasticity.Viscous.Exist.Representative
public import SpontaneousStochasticity.Viscous.Live.Process
public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.OnePointRealExtension
import SpontaneousStochasticity.Viscous.Killed.Cube
import SpontaneousStochasticity.FractionalNecas.OpenCube
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxUpperProcess
import MarkovProcess.Killed.ExitTimeIdentification
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Killed occupation on the compactification

The positive-shift comparison determines the undiscounted resolvent by
monotone convergence and gives a finite mean exit time on every centered
cube. Signed real test functions then follow by subtraction.
-/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MarkovProcess MarkovProcess.Semigroup
  MarkovProcess.SubMarkovKernelSemigroup MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (hd : 2 ≤ d)

private abbrev compactCube (z : Vec d) (r : ℝ) : Set (OnePoint (Vec d)) :=
  ((↑) : Vec d → OnePoint (Vec d)) '' openCube z r

omit [NeZero d] in
private theorem isOpen_compactCube (z : Vec d) (r : ℝ) : IsOpen (compactCube z r) :=
  OnePoint.isOpen_image_coe.mpr (viscousCube_domain z r).isOpen

private abbrev compactKilled (z : Vec d) (r lam : ℝ) (F : OnePoint (Vec d) → ℝ≥0∞)
    (x : Vec d) : ℝ≥0∞ :=
  let R := (viscousC0BarrierData hgamma j nu hd).resolvent
  letI := (viscousOnePointRegular hgamma j nu hd).metricSpace
  letI := (viscousOnePointRegular hgamma j nu hd).completeSpace
  IsConservative.killedResolvent R.onePointKernelSemigroup R.isConservative_onePointKernelSemigroup
    (compactCube z r) (isOpen_compactCube z r) lam F (x : OnePoint (Vec d))

private theorem compactKilled_pos (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : PositiveShift) {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hFQ : F =ᵐ[volume] (openCube z r).indicator F)
    {x : Vec d} (hx : x ∈ openCube z r) :
    compactKilled hgamma j nu hd z r (lam : ℝ)
      (PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))) x =
      ENNReal.ofReal ((viscousAnalyticData hgamma j nu hd).partC0Resolvent
        (viscousCube_domain z r) lam F hF hFD x) := by
  let A := viscousAnalyticData hgamma j nu hd
  let P := axisCubeBarrierData A (fun i => z i - r / 2) hr lam hF hF0 hFD
    (by simpa only [← FractionalNecas.necas_cube_eq_axisCube z r] using hFQ)
  have heq : P.V = openCube z r := (FractionalNecas.necas_cube_eq_axisCube z r).symm
  have hxP : x ∈ P.V := heq ▸ hx
  have hrep := A.eq_partC0Resolvent_of_isRepresentative P.hV P.lam P.hf P.hfD
    P.hutildeCont P.hutildeRep hxP
  have hchange (V : Set (Vec d)) (hV : IsOpenBoundedConvexDomain V)
      (hVQ : V = openCube z r) :
      A.partC0Resolvent hV lam F hF hFD x =
        A.partC0Resolvent (viscousCube_domain z r) lam F hF hFD x := by
    subst V
    rfl
  change P.utilde x = A.partC0Resolvent P.hV lam F hF hFD x at hrep
  exact (viscous_killedResolvent_eq_partResolvent_openCube hgamma j nu hd
    (viscousOnePointRegular hgamma j nu hd) z hr lam hF hF0 hFD hFQ hx).trans
    (congrArg ENNReal.ofReal (hrep.trans (hchange P.V P.hV heq)))

private theorem compactKilled_zero (z : Vec d) {r : ℝ} (hr : 0 < r)
    {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hFQ : F =ᵐ[volume] (openCube z r).indicator F)
    {x : Vec d} (hx : x ∈ openCube z r) :
    compactKilled hgamma j nu hd z r 0
      (PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))) x =
      ENNReal.ofReal ((viscousAnalyticData hgamma j nu hd).partGreenPotential
        (viscousCube_domain z r) F hF ((abs_nonneg (F 0)).trans (hFD 0)) hFD x) := by
  let := (viscousOnePointRegular hgamma j nu hd).metricSpace
  let := (viscousOnePointRegular hgamma j nu hd).completeSpace
  let R := (viscousC0BarrierData hgamma j nu hd).resolvent
  let A := viscousAnalyticData hgamma j nu hd
  let hQ := viscousCube_domain z r
  let G := PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))
  have hG : Measurable G :=
    PositiveC0ContractiveResolvent.measurable_onePointLiveExtension (ENNReal.measurable_ofReal.comp hF)
  have hpos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hident (n : ℕ) : compactKilled hgamma j nu hd z r ((n : ℝ) + 1)⁻¹ G x =
      ENNReal.ofReal (A.partShiftResolvent hQ F hF hFD ((n : ℝ) + 1)⁻¹ x) := by
    rw [A.partShiftResolvent_of_pos hQ hF hFD (hpos n) x]
    exact compactKilled_pos hgamma j nu hd z hr ⟨_, hpos n⟩ hF hF0 hFD hFQ hx
  have hmono : Monotone (fun n : ℕ => compactKilled hgamma j nu hd z r ((n : ℝ) + 1)⁻¹ G x) := by
    intro m n hmn
    exact IsConservative.killedResolvent_antitone R.onePointKernelSemigroup
      R.isConservative_onePointKernelSemigroup (compactCube z r) (isOpen_compactCube z r) G x
      (inv_anti₀ (by positivity) (add_le_add (Nat.cast_le.mpr hmn) le_rfl))
  have htend := ENNReal.tendsto_ofReal
    (TendstoUniformlyOn.tendsto_at
      (A.tendstoUniformlyOn_partShiftResolvent hQ hF ((abs_nonneg (F 0)).trans (hFD 0)) hFD) hx)
  have hlim := tendsto_nhds_unique (tendsto_atTop_iSup hmono)
    (htend.congr fun n => (hident n).symm)
  exact (IsConservative.killedResolvent_zero_eq_iSup R.onePointKernelSemigroup
    R.isConservative_onePointKernelSemigroup (compactCube z r) (isOpen_compactCube z r)
    hG (x : OnePoint (Vec d))).trans hlim

private theorem compactKilled_eq_rep (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hFQ : F =ᵐ[volume] (openCube z r).indicator F)
    {x : Vec d} (hx : x ∈ openCube z r) :
    compactKilled hgamma j nu hd z r lam
      (PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))) x =
      ENNReal.ofReal (viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD x) := by
  rcases hlam.eq_or_lt with hzero | hpos
  · subst lam
    rw [show viscousCubeRep hgamma j nu hd z hr 0 le_rfl F hF hFD x = _ from
      congrFun (viscousCubeRep_eq_partGreenPotential hgamma j nu hd z hr F hF
        ((abs_nonneg (F 0)).trans (hFD 0)) hFD) x]
    exact compactKilled_zero hgamma j nu hd z hr hF hF0 hFD hFQ hx
  · rw [show viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD x = _ from
      congrFun (viscousCubeRep_eq_partC0Resolvent hgamma j nu hd z hr ⟨lam, hpos⟩ F hF hFD) x]
    exact compactKilled_pos hgamma j nu hd z hr ⟨lam, hpos⟩ hF hF0 hFD hFQ hx

omit [NeZero d] in
private theorem killedResolvent_congr_on
    {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Nonempty E]
    (P : SubMarkovKernelSemigroup E) (hP : P.IsConservative) {U : Set E} (hU : IsOpen U)
    (lam : ℝ) {F G : E → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) (hFG : EqOn F G U)
    (x : E) :
    IsConservative.killedResolvent P hP U hU lam F x =
      IsConservative.killedResolvent P hP U hU lam G x := by
  rw [IsConservative.killedResolvent_eq_lintegral P hP U hU lam hF x,
    IsConservative.killedResolvent_eq_lintegral P hP U hU lam hG x]
  refine lintegral_congr fun w => lintegral_congr fun t => ?_
  congr 1
  by_cases ht : t ∈ {s : ℝ | ((Real.toNNReal s : NNReal) : ℝ≥0∞) < ContinuousPath.exitTime U w}
  · rw [indicator_of_mem ht, indicator_of_mem ht]
    exact hFG (ContinuousPath.mem_of_lt_exitTime U w _ ht)
  · rw [indicator_of_notMem ht, indicator_of_notMem ht]

/-- Every centered cube has finite mean exit time on the compactified process. -/
theorem viscous_compact_lintegral_exitTime_lt_top (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z r) :
    letI := (viscousOnePointRegular hgamma j nu hd).metricSpace
    letI := (viscousOnePointRegular hgamma j nu hd).completeSpace
    (∫⁻ w, ContinuousPath.exitTime (((↑) : Vec d → OnePoint (Vec d)) '' openCube z r) w
      ∂(viscousOnePointProcess hgamma j nu hd (x : OnePoint (Vec d)))) < ⊤ := by
  let := (viscousOnePointRegular hgamma j nu hd).metricSpace
  let := (viscousOnePointRegular hgamma j nu hd).completeSpace
  let R := (viscousC0BarrierData hgamma j nu hd).resolvent
  let Q := openCube z r
  let F : Vec d → ℝ := Q.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator (viscousCube_domain z r).isOpen.measurableSet
  have hF0 (y : Vec d) : 0 ≤ F y := indicator_nonneg (fun _ _ => zero_le_one) y
  have hF1 (y : Vec d) : |F y| ≤ 1 := by
    rw [abs_of_nonneg (hF0 y)]
    exact indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  have hFQ : F =ᵐ[volume] Q.indicator F := by
    apply Filter.Eventually.of_forall
    intro y
    by_cases hy : y ∈ Q
    · exact (indicator_of_mem hy F).symm
    · change Q.indicator (fun _ => (1 : ℝ)) y = Q.indicator F y
      rw [indicator_of_notMem hy, indicator_of_notMem hy]
  let G := PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))
  have hG : Measurable G :=
    PositiveC0ContractiveResolvent.measurable_onePointLiveExtension (ENNReal.measurable_ofReal.comp hF)
  have hG1 : EqOn (fun _ => (1 : ℝ≥0∞)) G (compactCube z r) := by
    rintro _ ⟨y, hy, rfl⟩
    change (1 : ℝ≥0∞) = ENNReal.ofReal (Q.indicator (fun _ => (1 : ℝ)) y)
    rw [indicator_of_mem hy, ENNReal.ofReal_one]
  change (∫⁻ w, ContinuousPath.exitTime (compactCube z r) w
    ∂(IsConservative.continuousProcess R.onePointKernelSemigroup
      R.isConservative_onePointKernelSemigroup (x : OnePoint (Vec d)))) < ⊤
  rw [IsConservative.lintegral_exitTime_eq_killedResolvent_zero R.onePointKernelSemigroup
    R.isConservative_onePointKernelSemigroup (compactCube z r) (isOpen_compactCube z r),
    killedResolvent_congr_on _ _ (isOpen_compactCube z r) 0 measurable_const hG hG1]
  change compactKilled hgamma j nu hd z r 0 G x < ⊤
  rw [compactKilled_zero hgamma j nu hd z hr hF hF0 hF1 hFQ hx]
  exact ENNReal.ofReal_lt_top

private theorem viscousCubeRep_eq_compact_integral_nonneg (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hFQ : F =ᵐ[volume] (openCube z r).indicator F)
    {x : Vec d} (hx : x ∈ openCube z r) :
    letI := (viscousOnePointRegular hgamma j nu hd).metricSpace
    letI := (viscousOnePointRegular hgamma j nu hd).completeSpace
    viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD x =
      ∫ w, occupationIntegral (((↑) : Vec d → OnePoint (Vec d)) '' openCube z r)
        lam (onePointRealExtension F) w ∂(viscousOnePointProcess hgamma j nu hd (x : OnePoint (Vec d))) := by
  let := (viscousOnePointRegular hgamma j nu hd).metricSpace
  let := (viscousOnePointRegular hgamma j nu hd).completeSpace
  let R := (viscousC0BarrierData hgamma j nu hd).resolvent
  have hD : 0 ≤ D := (abs_nonneg (F 0)).trans (hFD 0)
  have hFext (y : OnePoint (Vec d)) : 0 ≤ onePointRealExtension F y := by
    induction y using OnePoint.rec with
    | infty => rw [onePointRealExtension_infty]
    | coe y => exact hF0 y
  have hmean := viscous_compact_lintegral_exitTime_lt_top hgamma j nu hd z hr hx
  have h := ofReal_integral_occupationIntegral R.onePointKernelSemigroup
    R.isConservative_onePointKernelSemigroup (isOpen_compactCube z r) hlam
    (measurable_onePointRealExtension hF) hFext (abs_onePointRealExtension_le hD hFD)
    (x : OnePoint (Vec d)) hmean
  rw [ofReal_onePointRealExtension_eq_onePointLiveExtension] at h
  change ENNReal.ofReal _ = compactKilled hgamma j nu hd z r lam _ x at h
  rw [compactKilled_eq_rep hgamma j nu hd z hr lam hlam hF hF0 hFD hFQ hx] at h
  have hpos : 0 ≤ viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD x := by
    rcases hlam.eq_or_lt with hzero | hlam'
    · subst lam
      rw [show viscousCubeRep hgamma j nu hd z hr 0 le_rfl F hF hFD x = _ from
        congrFun (viscousCubeRep_eq_partGreenPotential hgamma j nu hd z hr F hF hD hFD) x]
      exact (viscousAnalyticData hgamma j nu hd).partGreenPotential_nonneg
        (viscousCube_domain z r) hF hF0 hD hFD x
    · rw [show viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD x = _ from
        congrFun (viscousCubeRep_eq_partC0Resolvent hgamma j nu hd z hr ⟨lam, hlam'⟩ F hF hFD) x]
      exact (viscousAnalyticData hgamma j nu hd).partC0Resolvent_nonneg
        (viscousCube_domain z r) ⟨lam, hlam'⟩ F hF hF0 hFD x
  have hInt : 0 ≤ ∫ w, occupationIntegral (compactCube z r) lam (onePointRealExtension F) w
      ∂(viscousOnePointProcess hgamma j nu hd (x : OnePoint (Vec d))) := by
    refine integral_nonneg fun w => integral_nonneg fun t => ?_
    exact mul_nonneg (Real.exp_pos _).le (hFext _)
  exact (ENNReal.ofReal_eq_ofReal_iff hInt hpos).mp h |>.symm

/-- The continuous Dirichlet representative of a bounded signed load
vanishing off the cube agrees with its compactified real occupation. -/
theorem viscousCubeRep_eq_compact_integral (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) {F : Vec d → ℝ} (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hFQ : ∀ y ∉ openCube z r, F y = 0)
    {x : Vec d} (hx : x ∈ openCube z r) :
    letI := (viscousOnePointRegular hgamma j nu hd).metricSpace
    letI := (viscousOnePointRegular hgamma j nu hd).completeSpace
    viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD x =
      ∫ w, occupationIntegral (((↑) : Vec d → OnePoint (Vec d)) '' openCube z r)
        lam (onePointRealExtension F) w ∂(viscousOnePointProcess hgamma j nu hd (x : OnePoint (Vec d))) := by
  let := (viscousOnePointRegular hgamma j nu hd).metricSpace
  let := (viscousOnePointRegular hgamma j nu hd).completeSpace
  let μ := viscousOnePointProcess hgamma j nu hd (x : OnePoint (Vec d))
  let p : Vec d → ℝ := fun y => max (F y) 0
  let n : Vec d → ℝ := fun y => max (-F y) 0
  have hp : Measurable p := hF.max measurable_const
  have hn : Measurable n := hF.neg.max measurable_const
  have hp₀ (y : Vec d) : 0 ≤ p y := le_max_right _ _
  have hn₀ (y : Vec d) : 0 ≤ n y := le_max_right _ _
  have hD : 0 ≤ D := (abs_nonneg (F 0)).trans (hFD 0)
  have hpD (y : Vec d) : |p y| ≤ D := by
    rw [abs_of_nonneg (hp₀ y)]
    exact max_le ((le_abs_self _).trans (hFD y)) hD
  have hnD (y : Vec d) : |n y| ≤ D := by
    rw [abs_of_nonneg (hn₀ y)]
    exact max_le ((neg_le_abs _).trans (hFD y)) hD
  have hsupp (g : Vec d → ℝ) (hg : ∀ y ∉ openCube z r, g y = 0) :
      g =ᵐ[volume] (openCube z r).indicator g := by
    apply Filter.Eventually.of_forall
    intro y
    by_cases hy : y ∈ openCube z r
    · exact (indicator_of_mem hy g).symm
    · rw [indicator_of_notMem hy, hg y hy]
  have hpQ := hsupp p fun y hy => by simp only [p, hFQ y hy, max_self]
  have hnQ := hsupp n fun y hy => by simp only [n, hFQ y hy, neg_zero, max_self]
  have hsplit : (fun y => p y - n y) = F := by
    funext y
    by_cases h : 0 ≤ F y
    · simp only [p, n, max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have h' := (lt_of_not_ge h).le
      simp only [p, n, max_eq_right h', max_eq_left (neg_nonneg.mpr h'), zero_sub, neg_neg]
  have hsubD (y : Vec d) : |p y - n y| ≤ D := by
    rw [show p y - n y = F y from congrFun hsplit y]
    exact hFD y
  have hsub := congrFun (congrArg DFunLike.coe
    (viscousCubeRep_sub hgamma j nu hd z hr lam hlam p n hp hn hpD hnD hsubD)) x
  change viscousCubeRep hgamma j nu hd z hr lam hlam (fun y => p y - n y) (hp.sub hn) hsubD x =
    _ - _ at hsub
  have hv (J : Vec d → ℝ) (hJ : J = F) (hJM : Measurable J)
      (hJB : ∀ y, |J y| ≤ D) :
      viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD x =
        viscousCubeRep hgamma j nu hd z hr lam hlam J hJM hJB x := by
    subst J
    rfl
  rw [hv _ hsplit (hp.sub hn) hsubD, hsub, viscousCubeRep_eq_compact_integral_nonneg hgamma j nu hd z hr lam hlam
    hp hp₀ hpD hpQ hx, viscousCubeRep_eq_compact_integral_nonneg hgamma j nu hd z hr lam hlam
    hn hn₀ hnD hnQ hx]
  have hmean := viscous_compact_lintegral_exitTime_lt_top hgamma j nu hd z hr hx
  have hQ := isOpen_compactCube z r
  have hpM := measurable_onePointRealExtension hp
  have hnM := measurable_onePointRealExtension hn
  have hpB := abs_onePointRealExtension_le hD hpD
  have hnB := abs_onePointRealExtension_le hD hnD
  change (∫ w, occupationIntegral (compactCube z r) lam (onePointRealExtension p) w ∂μ) -
      (∫ w, occupationIntegral (compactCube z r) lam (onePointRealExtension n) w ∂μ) =
      ∫ w, occupationIntegral (compactCube z r) lam (onePointRealExtension F) w ∂μ
  have hpInt := integrable_occupationIntegral hQ hlam hpM hpB (μ := μ) hmean
  have hnInt := integrable_occupationIntegral hQ hlam hnM hnB (μ := μ) hmean
  have hext : (fun y => onePointRealExtension p y - onePointRealExtension n y) =
      onePointRealExtension F := by
    funext y
    induction y using OnePoint.rec with
    | infty => rw [onePointRealExtension_infty, onePointRealExtension_infty,
        onePointRealExtension_infty, sub_zero]
    | coe y => exact congrFun hsplit y
  calc
    _ = ∫ w, occupationIntegral (compactCube z r) lam (onePointRealExtension p) w -
        occupationIntegral (compactCube z r) lam (onePointRealExtension n) w ∂μ :=
      (integral_sub hpInt hnInt).symm
    _ = _ := by
      apply integral_congr_ae
      have hae := ae_occupationIntegral_sub hlam hpM hnM hpB hnB (μ := μ) hQ hmean
      rw [hext] at hae
      exact hae.symm

end

end SpontaneousStochasticity.Viscous
