module

public import SpontaneousStochasticity.Viscous.Data.Localized
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxStreamBarrier
public import SpontaneousStochasticity.Viscous.Kernel.Vanishing
import SpontaneousStochasticity.Viscous.Kernel.AnalyticMass
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxUpperIdentities
import Algsuperdiff.StochasticProcess.Common.Semigroup.ResolventDenseRange
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Dense range of the deterministic whole-space resolvent -/

public section

namespace SpontaneousStochasticity.Viscous

open Filter Homogenization MeasureTheory Set Topology
open DivergenceFormProcess.Form
open DivergenceFormProcess.Form.WholeSpaceAnalyticData
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open MarkovProcess.Semigroup
open scoped ENNReal ZeroAtInfty

noncomputable section

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (hd : 2 ≤ d)

private theorem analytic_real_one (μ : PositiveShift) (x : Vec d) :
    (μ : ℝ) * (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal μ (fun _ : Vec d => (1 : ℝ))
      measurable_const (D := 1) (fun _ => by norm_num) x = 1 := by
  rw [(viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal_eq_toReal μ measurable_const
    (fun _ => by norm_num) (fun _ => by norm_num) x]
  have h := congrArg ENNReal.toReal (viscous_analytic_one hgamma j nu hd μ x)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal μ.property.le, ENNReal.toReal_one] using h

private theorem scaled_real_sub_value (μ : PositiveShift) (f : C₀(Vec d, ℝ)) (x : Vec d)
    {D : ℝ} (hD : ∀ y, |f y - f x| ≤ D) :
    (μ : ℝ) * (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal μ (fun y => f y - f x)
      (f.continuous.measurable.sub measurable_const) hD x =
    (μ : ℝ) * (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal μ f f.continuous.measurable
      (abs_le_norm_c0_generic f) x - f x := by
  rw [(viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal_sub μ
    (u := (f : Vec d → ℝ)) (v := fun _ => f x) f.continuous.measurable measurable_const
    (abs_le_norm_c0_generic f) (E := |f x|) (fun _ => le_rfl) hD x]
  have hsmul := (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal_smul μ (f x)
    (f := fun _ : Vec d => (1 : ℝ)) measurable_const (D := 1) (fun _ => by norm_num) x
  have hc : (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal μ (fun _ : Vec d => f x) measurable_const
      (D := |f x|) (fun _ => le_rfl) x =
      f x * (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal μ (fun _ : Vec d => (1 : ℝ))
        measurable_const (D := 1) (fun _ => by norm_num) x := by
    simpa only [mul_one] using! hsmul
  rw [hc, mul_sub, mul_left_comm (μ : ℝ), analytic_real_one hgamma j nu hd, mul_one]

private theorem scaled_real_sub_value_le (μ : PositiveShift) (f : C₀(Vec d, ℝ))
    (x : Vec d) {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (hmod : ∀ y, dist y x < r → |f y - f x| ≤ ε) :
    |(μ : ℝ) * (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal μ f f.continuous.measurable
      (abs_le_norm_c0_generic f) x - f x| ≤ ε + max (2 * ‖f‖) 1 * (viscousLocalizedSplit hgamma j nu hd).tail μ x r := by
  let g : Vec d → ℝ := fun y => f y - f x
  let v : Vec d → ℝ := (Metric.ball x r)ᶜ.indicator g
  have hg : Measurable g := f.continuous.measurable.sub measurable_const
  have hv : Measurable v := hg.indicator Metric.isOpen_ball.measurableSet.compl
  have hgD (y : Vec d) : |g y| ≤ 2 * ‖f‖ := by
    have h := (abs_sub (f y) (f x)).trans
      (add_le_add (abs_le_norm_c0_generic f y) (abs_le_norm_c0_generic f x))
    dsimp only [g]
    linarith only [h]
  have hvD (y : Vec d) : |v y| ≤ 2 * ‖f‖ := by
    classical
    by_cases hy : y ∈ (Metric.ball x r)ᶜ
    · simpa only [v, indicator_of_mem hy] using hgD y
    · simp only [v, indicator_of_notMem hy, abs_zero]
      positivity
  have hclose (y : Vec d) : |g y - v y| ≤ ε := by
    classical
    by_cases hy : y ∈ Metric.ball x r
    · simpa only [v, indicator_of_notMem (show y ∉ (Metric.ball x r)ᶜ from fun h => h hy),
        sub_zero] using hmod y hy
    · simpa only [v, indicator_of_mem (show y ∈ (Metric.ball x r)ᶜ from hy), sub_self,
        abs_zero] using hε
  have hzero (y : Vec d) (hy : y ∈ euclideanBall x r) : v y = 0 :=
    indicator_of_notMem
      (show y ∉ (Metric.ball x r)ᶜ from
        fun hy' => hy' (viscous_dist_lt_of_mem_euclideanBall hr.le hy)) _
  let u := (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal μ g hg hgD x
  let w := (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal μ v hv hvD x
  have hstable : |u - w| ≤ ε / (μ : ℝ) :=
    (viscousAnalyticData hgamma j nu hd).abs_analyticMinimalResolventReal_sub_le μ hg hv hgD hvD hclose x
  have hnear : (μ : ℝ) * |u - w| ≤ ε :=
    by simpa only [mul_comm] using (le_div_iff₀ μ.property).1 hstable
  have hfar := viscous_scaled_abs_analyticMinimalResolventReal_le_tail (viscousLocalizedSplit hgamma j nu hd) μ hv hvD hr hzero
  rw [← scaled_real_sub_value hgamma j nu hd μ f x hgD, abs_mul, abs_of_pos μ.property]
  change (μ : ℝ) * |u| ≤ _
  calc
    (μ : ℝ) * |u| ≤ (μ : ℝ) * (|u - w| + |w|) := by
      apply mul_le_mul_of_nonneg_left _ μ.property.le
      simpa only [sub_add_cancel] using abs_add_le (u - w) w
    _ ≤ _ := by rw [mul_add]; exact add_le_add hnear hfar

omit [NeZero d] in
private theorem eventually_small_outside_ball (f : C₀(Vec d, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Vec d, R < ‖x‖ → |f x| ≤ ε := by
  have he := (Metric.tendsto_nhds.mp f.zero_at_infty') ε hε
  obtain ⟨K, hK, hfK⟩ := Filter.mem_cocompact.mp he
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Vec d)
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have hxK : x ∉ K := fun h =>
    (not_lt_of_ge (show ‖x‖ ≤ R by simpa only [Metric.mem_closedBall, dist_zero_right] using hR h))
      ((le_max_left R 0).trans_lt hx)
  have h : dist (f x) 0 < ε := hfK hxK
  simpa only [Real.dist_eq, sub_zero] using h.le

/-- At sufficiently large shifts the scaled analytic resolvent approximates
a `C₀` function uniformly on the whole carrier. -/
private theorem eventually_scaled_real_sub_value_small (f : C₀(Vec d, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ : PositiveShift in atTop, ∀ x : Vec d,
      |(μ : ℝ) * (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal μ f f.continuous.measurable
        (abs_le_norm_c0_generic f) x - f x| ≤ ε := by
  have huc : UniformContinuous (f : Vec d → ℝ) := ZeroAtInftyContinuousMap.uniformContinuous f
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp huc
    (ε / 2) (half_pos hε)
  obtain ⟨R, hR, hsmall⟩ := eventually_small_outside_ball f (show 0 < ε / 4 by positivity)
  let r : Vec d → ℝ := fun x => max δ (‖x‖ - R)
  let K : ℝ := (d : ℝ) + (1 + (d : ℝ) * R) / δ
  have hK : 0 < K := by dsimp only [K]; positivity
  have hr (x : Vec d) : 0 < r x := hδ.trans_le (le_max_left _ _)
  have hxr (x : Vec d) : 1 + euclideanNorm x ≤ K * r x := by
    have hx : ‖x‖ ≤ r x + R := by linarith only [le_max_right δ (‖x‖ - R)]
    have he := (euclideanNorm_le_dimension_mul_norm x).trans
      (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d))
    have hδr : 1 + (d : ℝ) * R ≤ ((1 + (d : ℝ) * R) / δ) * r x := by
      convert mul_le_mul_of_nonneg_left (le_max_left δ (‖x‖ - R))
        (show 0 ≤ (1 + (d : ℝ) * R) / δ by positivity) using 1
      field_simp
    dsimp only [K]
    linarith only [he, hδr]
  have hall (x y : Vec d) (hy : dist y x < r x) : |f y - f x| ≤ ε / 2 := by
    rcases le_total (‖x‖ - R) δ with h | h
    · have hdist : dist y x < δ := by simpa only [r, max_eq_left h] using hy
      simpa only [Real.dist_eq] using (hmod hdist).le
    · have hx : R < ‖x‖ := by linarith only [hδ, h]
      have htri := dist_triangle_right x 0 y
      rw [dist_zero_right, dist_zero_left, dist_comm x y] at htri
      have hy' : dist y x < ‖x‖ - R := by simpa only [r, max_eq_right h] using hy
      have hyR : R < ‖y‖ := by linarith only [htri, hy']
      exact (abs_sub _ _).trans ((add_le_add (hsmall y hyR) (hsmall x hx)).trans
        (by linarith))
  obtain ⟨b, hb, hmajor⟩ := exists_viscous_tail_majorant hgamma j nu hd
    (μmin := 1) one_pos hK
  let C := max (2 * ‖f‖) 1
  have hcb : Tendsto (fun s => C * b s) atTop (𝓝 0) := by
    simpa only [mul_zero] using hb.const_mul C
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hcb (ε / 2) (half_pos hε)
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt t) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hsTop := (hsqrt.comp tendsto_positiveShift_coe_atTop).atTop_mul_const hδ
  filter_upwards [tendsto_positiveShift_coe_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    hsTop.eventually (eventually_ge_atTop (max 1 S))] with μ hμ hμscale
  intro x
  have hs : max 1 S ≤ Real.sqrt (μ : ℝ) * r x :=
    hμscale.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _))
  have htail := hmajor μ x (hr x) hμ (hxr x) ((le_max_left _ _).trans hs)
  have hsmall' := hS _ ((le_max_right _ _).trans hs)
  rw [Real.dist_eq, sub_zero] at hsmall'
  have hfar : C * (viscousLocalizedSplit hgamma j nu hd).tail μ x (r x) < ε / 2 :=
    (mul_le_mul_of_nonneg_left htail (zero_le_one.trans (le_max_right _ _))).trans_lt
      ((le_abs_self _).trans_lt hsmall')
  have hbound := scaled_real_sub_value_le hgamma j nu hd μ f x (hr x) (half_pos hε).le (hall x)
  linarith only [hbound, hfar]

private theorem viscous_scaled_c0_tendsto (f : C₀(Vec d, ℝ)) :
    Tendsto (fun μ : PositiveShift =>
      (μ : ℝ) • (viscousAnalyticData hgamma j nu hd).analyticMinimalC0ResolventOfVanishing (viscous_hasVanishing hgamma j nu hd) μ f)
      atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_scaled_real_sub_value_small hgamma j nu hd f (half_pos hε)] with μ hμ
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 ?_)
    (half_lt_self hε)
  intro x
  rw [Real.norm_eq_abs]
  exact hμ x

/-- The deterministic coefficient supplies the analytic inputs for its positive
contractive whole-space resolvent and its live Feller kernel. -/
theorem viscousC0BarrierData : WholeSpaceC0BarrierData (viscousAnalyticData hgamma j nu hd) where
  vanishing := viscous_hasVanishing hgamma j nu hd
  compactVanishing := viscous_compact_vanishing hgamma j nu hd
  denseRange := by
    let hV := viscous_hasVanishing hgamma j nu hd
    apply DivergenceFormProcess.Semigroup.denseRange_of_resolvent_identity_of_tendsto_scaled
      ((viscousAnalyticData hgamma j nu hd).analyticMinimalC0ResolventCLMOfVanishing hV)
      ((viscousAnalyticData hgamma j nu hd).analyticMinimalC0ResolventCLMOfVanishing_resolvent_identity hV)
    exact viscous_scaled_c0_tendsto hgamma j nu hd

end

end SpontaneousStochasticity.Viscous
