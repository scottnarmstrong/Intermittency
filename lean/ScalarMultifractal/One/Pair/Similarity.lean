module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
import MatrixChaos.Common.Dimension.Local
import MatrixChaos.Spectra.Addresses.Radii

/-! # Local dimensions under similarities (Section 14.1, Steps 2e and 3)

Source: `sections/14b-one.tex:142`, "`Φ_Q` maps `B(z, r)` onto `B(Φ_Q(z), 3^n r)`, so
`L(p_Q, Φ_Q(z)) = L(τ, z)`". -/

public section

open MeasureTheory Filter Topology Set MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

private theorem tendsto_div_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r ↦ r / c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r hr ↦ div_pos hr hc⟩
  have : Tendsto (fun r : ℝ ↦ r / c) (𝓝 0) (𝓝 (0 / c)) := tendsto_id.div_const c
  rw [zero_div] at this
  exact this.mono_left nhdsWithin_le_nhds

private theorem eventually_rpow_le {c s t : ℝ} (hc : 0 < c) (hst : s < t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (r / c) ^ t ≤ ENNReal.ofReal r ^ s := by
  have h : Tendsto (fun r : ℝ ↦ r ^ (t - s)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (t - s) (.inr (sub_pos.2 hst).le)).tendsto
    rw [Real.zero_rpow (sub_pos.2 hst).ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h.eventually_lt_const (Real.rpow_pos_of_pos hc t), eventually_mem_nhdsWithin]
    with r hr (hr0 : 0 < r)
  rw [ENNReal.ofReal_rpow_of_pos (div_pos hr0 hc), ENNReal.ofReal_rpow_of_pos hr0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.div_rpow hr0.le hc.le, div_le_iff₀ (Real.rpow_pos_of_pos hc t)]
  calc r ^ t = r ^ s * r ^ (t - s) := by rw [← Real.rpow_add hr0]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr.le (Real.rpow_nonneg hr0.le s)

private theorem lower_le {μ : Measure X} {ν : Measure Y} {x : X} {y : Y} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ν (Metric.ball y r) = μ (Metric.ball x (r / c))) :
    lowerLocalDim μ x ≤ lowerLocalDim ν y := by
  refine not_lt.1 fun hlt ↦ ?_
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hs2
  refine hs1.not_ge (Spectra.Addresses.le_lowerLocalDim_of_eventually_ballMass_le ?_)
  filter_upwards [h, (tendsto_div_const hc).eventually (eventually_ballMass_le_rpow ht2),
    eventually_rpow_le hc (EReal.coe_lt_coe_iff.1 ht1)] with r h1 h2 h3
  exact h1.trans_le (h2.trans h3)

private theorem upper_le {μ : Measure X} {ν : Measure Y} {x : X} {y : Y} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ν (Metric.ball y r) = μ (Metric.ball x (r / c))) :
    upperLocalDim ν y ≤ upperLocalDim μ x := by
  refine not_lt.1 fun hlt ↦ ?_
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hs2
  refine ht2.not_ge (Spectra.Addresses.upperLocalDim_le_of_eventually_rpow_le_ballMass ?_)
  have hcr := (tendsto_div_const hc).eventually
    (eventually_rpow_le (inv_pos.2 hc) (EReal.coe_lt_coe_iff.1 ht1))
  filter_upwards [h, (tendsto_div_const hc).eventually (eventually_rpow_le_ballMass hs1), hcr] with r h1 h2 h3
  rw [div_inv_eq_mul, div_mul_cancel₀ _ hc.ne'] at h3
  exact (h3.trans h2).trans_eq h1.symm

/-- If the balls of `ν` at `y` have the masses of the balls of `μ` at `x` with a radius smaller by a
factor, the local dimensions agree. -/
theorem localDim_eq_of_ball_eq {μ : Measure X} {ν : Measure Y} {x : X} {y : Y} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ν (Metric.ball y r) = μ (Metric.ball x (r / c))) :
    lowerLocalDim ν y = lowerLocalDim μ x ∧ upperLocalDim ν y = upperLocalDim μ x := by
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball x r) = ν (Metric.ball y (r / c⁻¹)) := by
    filter_upwards [(tendsto_div_const (inv_pos.2 hc)).eventually h] with r hr
    rw [hr, div_inv_eq_mul, mul_div_cancel_right₀ _ hc.ne']
  exact ⟨le_antisymm (lower_le (inv_pos.2 hc) h') (lower_le hc h),
    le_antisymm (upper_le hc h) (upper_le (inv_pos.2 hc) h')⟩

/-- The local dimensions of the image under a similarity with ratio `c`. -/
theorem localDim_map_of_dist {μ : Measure X} {φ : X → Y} (hφ : Measurable φ) {c : ℝ} (hc : 0 < c)
    (hd : ∀ x x', dist (φ x) (φ x') = c * dist x x') (x : X) :
    lowerLocalDim (μ.map φ) (φ x) = lowerLocalDim μ x ∧
      upperLocalDim (μ.map φ) (φ x) = upperLocalDim μ x := by
  refine localDim_eq_of_ball_eq hc (.of_forall fun r ↦ ?_)
  rw [Measure.map_apply hφ measurableSet_ball]
  refine congrArg μ (Set.ext fun x' ↦ ?_)
  rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, hd, lt_div_iff₀' hc]

end ScalarMultifractal.One.Pair
