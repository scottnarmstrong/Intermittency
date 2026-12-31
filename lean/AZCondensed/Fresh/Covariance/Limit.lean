module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Almost sure convergence from summable expected increments

Applied to the uniform norm on each compact spatial restriction in the
infinite-volume shell limit. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace AZCondensed.Fresh.Covariance

/-- Finite expected total variation of a sequence in a Banach space implies
almost sure convergence, with a unique pointwise limit. -/
theorem ae_existsUnique_tendsto_of_summable_expected_increments
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure Ω} (V : ℕ → Ω → E) (hV : ∀ n, AEStronglyMeasurable (V n) μ)
    (h : (∑' n, ∫⁻ ω, ‖V (n + 1) ω - V n ω‖ₑ ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∃! w : E, Tendsto (fun n ↦ V n ω) atTop (𝓝 w) := by
  have hm (n : ℕ) : AEMeasurable (fun ω ↦ ‖V (n + 1) ω - V n ω‖ₑ) μ :=
    ((hV (n + 1)).sub (hV n)).enorm
  have hfinite : (∫⁻ ω, ∑' n, ‖V (n + 1) ω - V n ω‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    exact h
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfinite] with ω hw
  have hs : Summable (fun n ↦ V (n + 1) ω - V n ω) :=
    .of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hw.ne)
  have ht := hs.hasSum.tendsto_sum_nat
  rw [funext fun n ↦ Finset.sum_range_sub (fun m ↦ V m ω) n] at ht
  have hwlim : Tendsto (fun n ↦ V n ω) atTop
      (𝓝 ((∑' i, (V (i + 1) ω - V i ω)) + V 0 ω)) := by
    simpa using ht.add_const (V 0 ω)
  exact ⟨_, hwlim, fun _ hw' ↦ tendsto_nhds_unique hw' hwlim⟩

/-- Locally uniform convergence follows from summable expected uniform-norm
increments along a compact exhaustion, with each compact allowed its own starting
index. -/
theorem ae_existsUnique_locallyUniform_limit
    {X E Ω : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (K : CompactExhaustion X) (V : ℕ → Ω → X → E) (N : ℕ → ℕ)
    (G : (j : ℕ) → ℕ → Ω → K j →ᵇ E)
    (hG : ∀ j n ω x, G j n ω x = V (n + N j) ω x)
    (hm : ∀ j n, AEStronglyMeasurable (G j n) μ)
    (hs : ∀ j, (∑' n, ∫⁻ ω, ‖G j (n + 1) ω - G j n ω‖ₑ ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∃! w : X → E, Continuous w ∧
      TendstoLocallyUniformly (fun n ↦ V n ω) w atTop := by
  classical
  have he (j : ℕ) := ae_existsUnique_tendsto_of_summable_expected_increments (G j) (hm j) (hs j)
  filter_upwards [ae_all_iff.2 he] with ω hω
  choose L hL using fun j ↦ (hω j).exists
  have hu (j : ℕ) : TendstoUniformly (fun n (x : K j) ↦ V n ω x) (L j) atTop := by
    have hh := Metric.tendstoUniformly_iff.1
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hL j))
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hh ε hε)
    refine eventually_atTop.2 ⟨m + N j, fun n hn x ↦ ?_⟩
    simpa only [hG, Nat.sub_add_cancel (show N j ≤ n by omega)] using
      hm (n - N j) (show m ≤ n - N j by omega) x
  let w (x : X) := L (K.find x) ⟨x, K.mem_find x⟩
  have heq (j : ℕ) : (fun x : K j ↦ w x) = L j := by
    funext x
    exact tendsto_nhds_unique ((hu (K.find x.1)).tendsto_at ⟨x.1, K.mem_find x.1⟩)
      ((hu j).tendsto_at x)
  have hw : TendstoLocallyUniformly (fun n ↦ V n ω) w atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro S hS
    obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hS
    apply TendstoUniformlyOn.mono _ hj
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    change TendstoUniformly (fun n (x : K j) ↦ V n ω x) (fun x ↦ w x) atTop
    rw [heq j]
    exact hu j
  refine ⟨w, ⟨?_, hw⟩, fun w' hw' ↦ ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨j, hj⟩ := K.exists_mem_nhds x
    have hl : ContinuousOn w (K j) := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun x : K j ↦ w x)
      rw [heq j]
      exact (L j).continuous
    exact (hl x (mem_of_mem_nhds hj)).continuousAt hj
  · funext x
    exact tendsto_nhds_unique
      (hw'.2.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ _))
      (hw.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ _))

/-- A bound for the difference from a sequence passes to its almost-sure
limit, with no change in the bound. -/
theorem eLpNorm_sub_le_of_ae_tendsto
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {V : ℕ → Ω → E} {W Y : Ω → E} {p C : ℝ≥0∞}
    (hV : ∀ n, AEStronglyMeasurable (V n) μ) (hW : AEStronglyMeasurable W μ)
    (hY : AEStronglyMeasurable Y μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ V n ω) atTop (𝓝 (W ω)))
    (hbound : ∀ᶠ n in atTop, eLpNorm (V n - Y) p μ ≤ C) :
    eLpNorm (W - Y) p μ ≤ C :=
  Lp.eLpNorm_le_of_ae_tendsto hbound (fun n ↦ (hV n).sub hY) (hW.sub hY)
    (hlim.mono fun _ h ↦ h.sub tendsto_const_nhds)

/-- An almost-sure pointwise limit and a limit in L² of the same sequence agree. -/
theorem ae_eq_of_ae_tendsto_of_eLpNorm_sub_tendsto_zero
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {V : ℕ → Ω → E} {W Y : Ω → E}
    (hV : ∀ n, AEStronglyMeasurable (V n) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ V n ω) atTop (𝓝 (W ω)))
    (h₂ : Tendsto (fun n ↦ eLpNorm (V n - Y) 2 μ) atTop (𝓝 0)) :
    W =ᵐ[μ] Y := by
  apply tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae hV hlim)
  exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h₂

end AZCondensed.Fresh.Covariance
