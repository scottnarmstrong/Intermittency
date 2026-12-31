module

public import SpontaneousStochasticity.Viscous.Data.Localized
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.C0FromVanishing
import SpontaneousStochasticity.Viscous.Kernel.LocalizedTail
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.Vanishing
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxUpperIdentities

/-! # Vanishing at infinity for the deterministic whole-space resolvent -/

public section

namespace SpontaneousStochasticity.Viscous

open Filter Homogenization MeasureTheory Set Topology
open DivergenceFormProcess.Decay DivergenceFormProcess.Form
open DivergenceFormProcess.Form.WholeSpaceAnalyticData
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open MarkovProcess.Semigroup
open scoped ENNReal ZeroAtInfty

noncomputable section

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem viscous_dist_lt_of_mem_euclideanBall {x y : Vec d} {r : ℝ} (hr : 0 ≤ r)
    (hy : y ∈ euclideanBall x r) : dist y x < r := by
  rw [dist_eq_norm]
  exact (norm_le_euclideanNorm (y - x)).trans_lt (euclideanNorm_sub_lt_of_mem_euclideanBall hr hy)

/-- Tail control for signed bounded data vanishing on the source-free ball. -/
theorem viscous_scaled_abs_analyticMinimalResolventReal_le_tail
    {A : WholeSpaceAnalyticData d} (L : WholeSpaceLocalizedSplitData A)
    (μ : PositiveShift) {f : Vec d → ℝ} (hf : Measurable f) {D : ℝ}
    (hfD : ∀ y, |f y| ≤ D) {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hzero : ∀ y ∈ euclideanBall x r, f y = 0) :
    (μ : ℝ) * |A.analyticMinimalResolventReal μ f hf hfD x| ≤ max D 1 * L.tail μ x r := by
  let C := max D 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  let g : Vec d → ℝ := fun y => C⁻¹ * f y
  have hg : Measurable g := measurable_const.mul hf
  have hg1 : ∀ y, |g y| ≤ 1 := by
    intro y
    dsimp only [g]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hC.le)]
    exact (inv_mul_le_one₀ hC).2 ((hfD y).trans (le_max_left _ _))
  have hgzero : ∀ y ∈ euclideanBall x r, g y = 0 := by
    intro y hy
    simp only [g, hzero y hy, mul_zero]
  have hpart (u : Vec d → ℝ) (hu : Measurable u) (hu1 : ∀ y, |u y| ≤ 1)
      (hu0 : ∀ y ∈ euclideanBall x r, u y = 0) :
      (μ : ℝ) * (A.analyticMinimalResolvent μ (analyticPositivePart u)
        (measurable_analyticPositivePart hu) (abs_analyticPositivePart_le hu1) x).toReal ≤
        L.tail μ x r :=
    A.mul_toReal_analyticMinimalResolvent_le_localizedTail L μ
      (measurable_analyticPositivePart hu) (fun _ => le_max_right _ _)
      (abs_analyticPositivePart_le hu1) hr
      (fun y hy => by simp only [analyticPositivePart, hu0 y hy, max_self])
  have hpos := hpart g hg hg1 hgzero
  have hneg := hpart (fun y => -g y) hg.neg
    (fun y => by simpa only [abs_neg] using hg1 y)
    (fun y hy => by simp only [hgzero y hy, neg_zero])
  have hscaled : (μ : ℝ) * |A.analyticMinimalResolventReal μ g hg hg1 x| ≤ L.tail μ x r := by
    unfold analyticMinimalResolventReal
    rw [← abs_of_nonneg μ.property.le, ← abs_mul, mul_sub, abs_sub_le_iff]
    exact ⟨(sub_le_self _ (mul_nonneg μ.property.le ENNReal.toReal_nonneg)).trans hpos,
      (sub_le_self _ (mul_nonneg μ.property.le ENNReal.toReal_nonneg)).trans hneg⟩
  have heq : A.analyticMinimalResolventReal μ f hf hfD x =
      C * A.analyticMinimalResolventReal μ g hg hg1 x := by
    have hfg : f = fun y => C * g y := by
      funext y
      simp only [g, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    have hsmul := A.analyticMinimalResolventReal_smul μ C hg hg1 x
    exact (A.analyticMinimalResolventReal_eq_of_eq μ hfg hf (hg.const_smul C) hfD _ x).trans hsmul
  rw [heq, abs_mul, abs_of_nonneg hC.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hscaled hC.le

variable {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (hd : 2 ≤ d)

theorem exists_viscous_tail_majorant {μmin K : ℝ} (hμmin : 0 < μmin) (hK : 0 < K) :
    ∃ b : ℝ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ (μ : PositiveShift) (x : Vec d) {r : ℝ}, 0 < r → μmin ≤ (μ : ℝ) →
        1 + euclideanNorm x ≤ K * r → 1 ≤ Real.sqrt (μ : ℝ) * r →
        (viscousLocalizedSplit hgamma j nu hd).tail μ x r ≤ b (Real.sqrt (μ : ℝ) * r) :=
  exists_viscous_localized_tail_majorant (viscousLocalizedSplit hgamma j nu hd)
    (viscousLocalBoundConstant_pos hgamma j) (viscousFreezingAmplitude_pos hgamma j nu)
    (div_nonneg (by norm_num) hgamma.1.le) hμmin hK
    (viscousLocalizedSplit_freezingRadius hgamma j nu hd)
    (viscousLocalizedSplit_roughBound hgamma j nu hd)
    (viscousLocalizedSplit_smoothDivBound hgamma j nu hd)

private theorem tendsto_signed_compact (μ : PositiveShift) {f : Vec d → ℝ}
    (hf : Measurable f) {D : ℝ} (hfD : ∀ y, |f y| ≤ D) (hc : HasCompactSupport f) :
    Tendsto (fun x => (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal
      μ f hf hfD x) (cocompact (Vec d)) (𝓝 0) := by
  let A := viscousAnalyticData hgamma j nu hd
  let L := viscousLocalizedSplit hgamma j nu hd
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Vec d)
  let K : ℝ := 2 * (1 + (d : ℝ))
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨b, hb, hmajor⟩ := exists_viscous_tail_majorant hgamma j nu hd μ.property hK
  let r : Vec d → ℝ := fun x => ‖x‖ / 2
  have hrTop : Tendsto r (cocompact (Vec d)) atTop := by
    have h := (tendsto_norm_cocompact_atTop (E := Vec d)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)
    convert h using 1
    ext x
    dsimp only [r]
    ring
  have hsTop : Tendsto (fun x => Real.sqrt (μ : ℝ) * r x) (cocompact (Vec d)) atTop :=
    hrTop.const_mul_atTop (Real.sqrt_pos.2 μ.property)
  have he := (hb.comp hsTop).const_mul (max D 1)
  have he' : Tendsto (fun x => max D 1 * b (Real.sqrt (μ : ℝ) * r x) / (μ : ℝ))
      (cocompact (Vec d)) (𝓝 0) := by
    simpa only [mul_zero, zero_div, Function.comp_apply] using he.div_const (μ : ℝ)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he'
  filter_upwards [hrTop.eventually (eventually_gt_atTop (max R 1)),
    hsTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hs
  have hr : 0 < r x := zero_lt_one.trans_le (le_max_right _ _) |>.trans hx
  have hxr : 1 + euclideanNorm x ≤ K * r x := by
    have he := euclideanNorm_le_dimension_mul_norm x
    have hx1 := (le_max_right R 1).trans hx.le
    dsimp only [r, K] at hx1 ⊢
    linarith only [he, hx1]
  have hzero : ∀ y ∈ euclideanBall x (r x), f y = 0 := by
    intro y hy
    by_contra hfy
    have hyR : ‖y‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        hR (subset_tsupport _ (show y ∈ Function.support f from hfy))
    have hdist := viscous_dist_lt_of_mem_euclideanBall hr.le hy
    have htri := dist_triangle_right x 0 y
    rw [dist_zero_right, dist_zero_left, dist_comm x y] at htri
    have hRx := (le_max_left R 1).trans_lt hx
    dsimp only [r] at hdist hRx
    linarith only [htri, hdist, hRx, hyR]
  have htail := viscous_scaled_abs_analyticMinimalResolventReal_le_tail L μ hf hfD hr hzero
  have hbound := hmajor μ x hr le_rfl hxr hs
  change |A.analyticMinimalResolventReal μ f hf hfD x| ≤
    max D 1 * b (Real.sqrt (μ : ℝ) * r x) / (μ : ℝ)
  rw [le_div_iff₀ μ.property, mul_comm _ (μ : ℝ)]
  exact htail.trans (mul_le_mul_of_nonneg_left hbound (zero_le_one.trans (le_max_right _ _)))

/-- Positive bounded compactly supported loads have vanishing minimal resolvents. -/
theorem viscous_compact_vanishing (μ : PositiveShift) {f : Vec d → ℝ}
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) {D : ℝ}
    (hfD : ∀ y, |f y| ≤ D) (hc : HasCompactSupport f) :
    Tendsto (fun x => ((viscousAnalyticData hgamma j nu hd).analyticMinimalResolvent
      μ f hf hfD x).toReal) (cocompact (Vec d)) (𝓝 0) := by
  apply (tendsto_signed_compact hgamma j nu hd μ hf hfD hc).congr
  exact fun x => (viscousAnalyticData hgamma j nu hd).analyticMinimalResolventReal_eq_toReal
    μ hf hf0 hfD x

/-- The signed analytic minimal resolvent preserves vanishing at infinity. -/
theorem viscous_hasVanishing :
    (viscousAnalyticData hgamma j nu hd).HasVanishingAnalyticMinimalResolvent := by
  let A := viscousAnalyticData hgamma j nu hd
  intro μ f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := (μ : ℝ) * (ε / 2)
  have hδ : 0 < δ := mul_pos μ.property (half_pos hε)
  have he := (Metric.tendsto_nhds.mp f.zero_at_infty') δ hδ
  obtain ⟨K, hK, hfK⟩ := Filter.mem_cocompact.mp he
  let g := K.indicator (f : Vec d → ℝ)
  have hg : Measurable g := f.continuous.measurable.indicator hK.isClosed.measurableSet
  have hgD (y : Vec d) : |g y| ≤ ‖f‖ := by
    classical
    by_cases hy : y ∈ K
    · simpa only [g, indicator_of_mem hy] using abs_le_norm_c0_generic f y
    · simpa only [g, indicator_of_notMem hy, abs_zero] using norm_nonneg f
  have hgK : HasCompactSupport g := HasCompactSupport.intro hK (fun y hy => indicator_of_notMem hy _)
  have hfg (y : Vec d) : |f y - g y| ≤ δ := by
    classical
    by_cases hy : y ∈ K
    · simp only [g, indicator_of_mem hy, sub_self, abs_zero]
      exact hδ.le
    · have hsmall : dist (f y) 0 < δ := hfK hy
      rw [Real.dist_eq, sub_zero] at hsmall
      simpa only [g, indicator_of_notMem hy, sub_zero] using hsmall.le
  have hvan := (Metric.tendsto_nhds.mp (tendsto_signed_compact hgamma j nu hd μ hg hgD hgK))
    (ε / 2) (half_pos hε)
  filter_upwards [hvan] with x hx
  rw [Real.dist_eq, sub_zero] at hx ⊢
  have hstable := A.abs_analyticMinimalResolventReal_sub_le μ f.continuous.measurable hg
    (abs_le_norm_c0_generic f) hgD hfg x
  have hdiv : δ / (μ : ℝ) = ε / 2 := by dsimp only [δ]; field_simp [μ.property.ne']
  rw [hdiv] at hstable
  let u := A.analyticMinimalResolventReal μ f f.continuous.measurable (abs_le_norm_c0_generic f) x
  let v := A.analyticMinimalResolventReal μ g hg hgD x
  change |u| < ε
  have h := abs_add_le (u - v) v
  rw [sub_add_cancel] at h
  exact h.trans_lt (by
    change |u - v| ≤ ε / 2 at hstable
    change |v| < ε / 2 at hx
    linarith only [hstable, hx])

end

end SpontaneousStochasticity.Viscous
