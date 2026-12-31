module

public import SpontaneousStochasticity.ABKLawTransfer.Killed
public import SpontaneousStochasticity.Viscous.Exist.Occupation
import SpontaneousStochasticity.Viscous.Exist.Transport
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitTimePDEProcess
import MarkovProcess.Killed.ExitTimeIdentification

/-!
# Signed occupations under the Euclidean ABK law

The zero-discount comparison with the constant load gives finite mean exit
time. This allows real occupation integrals for signed loads and their
transport from compactified to Euclidean paths.
-/

public section

namespace SpontaneousStochasticity.ABKLawTransfer

open Algsuperdiff.Section3 Algsuperdiff.Section5.Field
open DivergenceFormProcess.Form DivergenceFormProcess.LiveRestriction Homogenization MarkovProcess MarkovProcess.Semigroup
  MarkovProcess.SubMarkovKernelSemigroup MeasureTheory Set
open SpontaneousStochasticity.Viscous
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} [NeZero d] (M : ABKModel d) (omega : FullSample d M.gamma)
  (hg : 0 < M.gamma ∧ M.gamma ≤ (1 : ℝ) / 32)
  (hregular : omega.1.1 ∈ OmegaReg d M.gamma)

omit [NeZero d] in
private theorem abk_datum_ae_indicator {Q : Set (Vec d)} {F : Vec d → ℝ}
    (hoff : ∀ y ∉ Q, F y = 0) : F =ᵐ[volume] Q.indicator F := by
  apply Filter.Eventually.of_forall
  intro y
  by_cases hy : y ∈ Q
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, hoff y hy]

include hg hregular in
private theorem abk_compact_mean_exit (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z r) :
    let hreg := (streamExhaustionTailInput M omega).toOnePointRegular
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    (∫⁻ w, ContinuousPath.exitTime (abkCompactCube z r) w
      ∂(streamProcess M omega (x : OnePoint (Vec d)))) < ⊤ := by
  let R := streamWholeSpaceResolvent M omega
  let hreg := (streamExhaustionTailInput M omega).toOnePointRegular
  let := hreg.metricSpace
  let := hreg.completeSpace
  let Q := openCube z r
  let F : Vec d → ℝ := Q.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator (viscousCube_domain z r).isOpen.measurableSet
  have hF0 (y : Vec d) : 0 ≤ F y := indicator_nonneg (fun _ _ => zero_le_one) y
  have hF1 (y : Vec d) : |F y| ≤ 1 := by
    rw [abs_of_nonneg (hF0 y)]
    exact indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  let G := PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))
  have hG1 : EqOn (fun _ => (1 : ℝ≥0∞)) G (abkCompactCube z r) := by
    rintro _ ⟨y, hy, rfl⟩
    change (1 : ℝ≥0∞) = ENNReal.ofReal (Q.indicator (fun _ => (1 : ℝ)) y)
    rw [indicator_of_mem hy, ENNReal.ofReal_one]
  change (∫⁻ w, ContinuousPath.exitTime (abkCompactCube z r) w
    ∂(IsConservative.continuousProcess R.onePointKernelSemigroup
      R.isConservative_onePointKernelSemigroup (x : OnePoint (Vec d)))) < ⊤
  rw [IsConservative.lintegral_exitTime_eq_killedResolvent_zero R.onePointKernelSemigroup
    R.isConservative_onePointKernelSemigroup (abkCompactCube z r) (isOpen_abkCompactCube z r),
    killedResolvent_congr_of_eqOn _ _ _ (isOpen_abkCompactCube z r) 0 hG1]
  change abkCompactKilled M omega z r 0 G x < ⊤
  rw [abkCompactKilled_zero_eq_rep M omega hg hregular z hr hF hF0 hF1
    (abk_datum_ae_indicator (fun _ hy => indicator_of_notMem hy _)) hx]
  exact ENNReal.ofReal_lt_top

include hg hregular in
/-- At every start within the cube, the Euclidean ABK law has finite mean exit time. -/
theorem abkLivePathLaw_lintegral_exitTime_lt_top (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z r) :
    (∫⁻ w, ContinuousPath.exitTime (openCube z r) w ∂(abkLivePathLaw M omega x).toMeasure) < ⊤ := by
  let hreg := (streamExhaustionTailInput M omega).toOnePointRegular
  let := hreg.metricSpace
  let := hreg.completeSpace
  have hmap : (abkLivePathLaw M omega x).toMeasure.map (pathPostcomp (liveEmbedding (Vec d))) =
      streamProcess M omega (x : OnePoint (Vec d)) :=
    abkLivePathLaw_map_livePath M omega x
  rw [← viscous_lintegral_exitTime_map_liveEmbedding (openCube z r)
    (abkLivePathLaw M omega x).toMeasure livePath_measurableEmbedding,
    hmap]
  exact abk_compact_mean_exit M omega hg hregular z hr hx

private theorem abkRep_eq_live_integral_nonneg (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hoff : ∀ y ∉ openCube z r, F y = 0)
    {x : Vec d} (hx : x ∈ openCube z r) :
    viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension
      z hr lam hlam F hF hFD x =
      ∫ w, occupationIntegral (openCube z r) lam F w ∂(abkLivePathLaw M omega x).toMeasure := by
  let R := streamWholeSpaceResolvent M omega
  let hreg := (streamExhaustionTailInput M omega).toOnePointRegular
  let := hreg.metricSpace
  let := hreg.completeSpace
  let A := viscousAnalyticData hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension
  let hQ := viscousCube_domain z r
  let v := viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension
    z hr lam hlam F hF hFD
  have hD : 0 ≤ D := (abs_nonneg (F 0)).trans (hFD 0)
  have hFext (y : OnePoint (Vec d)) : 0 ≤ onePointRealExtension F y := by
    induction y using OnePoint.rec with
    | infty => rw [onePointRealExtension_infty]
    | coe y => exact hF0 y
  have hcompact := ofReal_integral_occupationIntegral R.onePointKernelSemigroup
    R.isConservative_onePointKernelSemigroup (isOpen_abkCompactCube z r) hlam
    (measurable_onePointRealExtension hF) hFext (abs_onePointRealExtension_le hD hFD)
    (x : OnePoint (Vec d)) (abk_compact_mean_exit M omega hg hregular z hr hx)
  rw [ofReal_onePointRealExtension_eq_onePointLiveExtension] at hcompact
  change ENNReal.ofReal (∫ w, occupationIntegral (abkCompactCube z r) lam
      (onePointRealExtension F) w ∂(streamProcess M omega (x : OnePoint (Vec d)))) =
      abkCompactKilled M omega z r lam
        (PositiveC0ContractiveResolvent.onePointLiveExtension (fun y => ENNReal.ofReal (F y))) x at hcompact
  have hmap : (abkLivePathLaw M omega x).toMeasure.map (pathPostcomp (liveEmbedding (Vec d))) =
      streamProcess M omega (x : OnePoint (Vec d)) :=
    abkLivePathLaw_map_livePath M omega x
  rw [← hmap, viscous_integral_occupationIntegral_map_liveEmbedding
    (openCube z r) lam F _ livePath_measurableEmbedding] at hcompact
  have hInt : 0 ≤ ∫ w, occupationIntegral (openCube z r) lam F w
      ∂(abkLivePathLaw M omega x).toMeasure :=
    integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (hF0 _)
  have hFQ := abk_datum_ae_indicator hoff
  refine ((ENNReal.ofReal_eq_ofReal_iff hInt (q := v x) ?_).mp ?_).symm
  · rcases hlam.eq_or_lt with hzero | hpos
    · subst lam
      change 0 ≤ viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩
        M.shellPrefix.dimension z hr 0 le_rfl F hF hFD x
      rw [congrFun (viscousCubeRep_eq_partGreenPotential hg ⟨omega.1.1, hregular⟩
        ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr F hF hD hFD) x]
      exact A.partGreenPotential_nonneg hQ hF hF0 hD hFD x
    · change 0 ≤ viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩
        M.shellPrefix.dimension z hr lam hlam F hF hFD x
      rw [congrFun (viscousCubeRep_eq_partC0Resolvent hg ⟨omega.1.1, hregular⟩
        ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr ⟨lam, hpos⟩ F hF hFD) x]
      exact A.partC0Resolvent_nonneg hQ ⟨lam, hpos⟩ F hF hF0 hFD x
  · refine hcompact.trans ?_
    rcases hlam.eq_or_lt with hzero | hpos
    · subst lam
      exact abkCompactKilled_zero_eq_rep M omega hg hregular z hr hF hF0 hFD hFQ hx
    · exact abkCompactKilled_pos_eq_rep M omega hg hregular z hr ⟨lam, hpos⟩ hF hF0 hFD hFQ hx

/-- The anchored killed resolvent represents ABK occupation for every
nonnegative discount and signed bounded measurable load extended by zero. -/
theorem viscousCubeRep_eq_abk_occupation (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) {F : Vec d → ℝ} (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hoff : ∀ y ∉ openCube z r, F y = 0)
    {x : Vec d} (hx : x ∈ openCube z r) :
    viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension
      z hr lam hlam F hF hFD x =
      ∫ w, occupationIntegral (openCube z r) lam F w ∂(abkLivePathLaw M omega x).toMeasure := by
  let Q := openCube z r
  let μ := (abkLivePathLaw M omega x).toMeasure
  let p : Vec d → ℝ := fun y => max (F y) 0
  let n : Vec d → ℝ := fun y => max (-F y) 0
  have hp : Measurable p := hF.max measurable_const
  have hn : Measurable n := hF.neg.max measurable_const
  have hD := (abs_nonneg (F 0)).trans (hFD 0)
  have hp₀ (y : Vec d) : 0 ≤ p y := le_max_right _ _
  have hn₀ (y : Vec d) : 0 ≤ n y := le_max_right _ _
  have hpD (y : Vec d) : |p y| ≤ D :=
    (abs_of_nonneg (hp₀ y)).trans_le (max_le ((le_abs_self _).trans (hFD y)) hD)
  have hnD (y : Vec d) : |n y| ≤ D :=
    (abs_of_nonneg (hn₀ y)).trans_le (max_le ((neg_le_abs _).trans (hFD y)) hD)
  have hpQ (y : Vec d) (hy : y ∉ Q) : p y = 0 := by simp only [p, hoff y hy, max_self]
  have hnQ (y : Vec d) (hy : y ∉ Q) : n y = 0 := by simp only [n, hoff y hy, neg_zero, max_self]
  have hsplit : (fun y => p y - n y) = F := by
    funext y
    by_cases h : 0 ≤ F y
    · simp only [p, n, max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have h' := (lt_of_not_ge h).le
      simp only [p, n, max_eq_right h', max_eq_left (neg_nonneg.mpr h'), zero_sub, neg_neg]
  have hsubD (y : Vec d) : |p y - n y| ≤ D := by
    rw [show p y - n y = F y from congrFun hsplit y]
    exact hFD y
  have hsub := DFunLike.congr_fun (viscousCubeRep_sub hg ⟨omega.1.1, hregular⟩
    ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension z hr lam hlam p n hp hn hpD hnD hsubD) x
  simp only [ContinuousMap.sub_apply] at hsub
  have hrepEq : viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension
      z hr lam hlam (fun y => p y - n y) (hp.sub hn) hsubD =
      viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension
        z hr lam hlam F hF hFD := by
    congr 1
  rw [hrepEq,
    abkRep_eq_live_integral_nonneg M omega hg hregular z hr lam hlam hp hp₀ hpD hpQ hx,
    abkRep_eq_live_integral_nonneg M omega hg hregular z hr lam hlam hn hn₀ hnD hnQ hx] at hsub
  refine hsub.trans ?_
  have hQ := (viscousCube_domain z r).isOpen
  have hmean := abkLivePathLaw_lintegral_exitTime_lt_top M omega hg hregular z hr hx
  rw [← integral_sub (integrable_occupationIntegral hQ hlam hp hpD (μ := μ) hmean)
    (integrable_occupationIntegral hQ hlam hn hnD (μ := μ) hmean)]
  apply integral_congr_ae
  have hae := ae_occupationIntegral_sub hlam hp hn hpD hnD (μ := μ) hQ hmean
  rw [hsplit] at hae
  exact hae.symm

end

end SpontaneousStochasticity.ABKLawTransfer
