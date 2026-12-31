module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Elementary lemmas for the passage `φ^N ∘ ψ^N → φ ∘ ψ̄`

Mean value inequality in `ℝ≥0∞` with a squared bound, an arithmetic-geometric mean inequality,
nets of a random point in a dense sequence, and `L²`-convergence turned into eventual bounds of
lower integrals.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos

variable {E : Type*} [NormedAddCommGroup E]

/-- Mean value inequality on a closed ball: `‖f x - f x'‖² ≤ H ‖x - x'‖²` when
`sup ‖Df‖² ≤ H` on the ball. -/
theorem enorm_sub_sq_le_of_iSup_fderiv [NormedSpace ℝ E] {f : E → E} (hf : Differentiable ℝ f) {R : ℝ} {H : ℝ≥0∞}
    (hH : ⨆ y : Metric.closedBall (0 : E) R, ‖fderiv ℝ f y‖ₑ ^ 2 ≤ H)
    {x x' : E} (hx : x ∈ Metric.closedBall (0 : E) R) (hx' : x' ∈ Metric.closedBall (0 : E) R) :
    ‖f x - f x'‖ₑ ^ 2 ≤ H * ‖x - x'‖ₑ ^ 2 := by
  rcases eq_or_ne H ∞ with rfl | hHt
  · rcases eq_or_ne ‖x - x'‖ₑ 0 with h0 | h0
    · have : x = x' := sub_eq_zero.1 (enorm_eq_zero.1 h0)
      subst this
      simp
    · simp [h0]
  have hb : ∀ y ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ f y‖ ≤ Real.sqrt H.toReal := by
    intro y hy
    have h1 : ‖fderiv ℝ f y‖ₑ ^ 2 ≤ H := (le_iSup (fun y : Metric.closedBall (0 : E) R =>
      ‖fderiv ℝ f y‖ₑ ^ 2) ⟨y, hy⟩).trans hH
    have h2 : ‖fderiv ℝ f y‖ ^ 2 ≤ H.toReal := by
      have := ENNReal.toReal_mono hHt h1
      simpa [ENNReal.toReal_pow] using this
    exact Real.le_sqrt_of_sq_le h2
  have hm := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf y) hb hx' hx
  have h3 : ‖f x - f x'‖ ^ 2 ≤ H.toReal * ‖x - x'‖ ^ 2 := by
    calc ‖f x - f x'‖ ^ 2 ≤ (Real.sqrt H.toReal * ‖x - x'‖) ^ 2 := by
          gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [← ofReal_norm, ← ofReal_norm (x - x'), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_toReal hHt,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal h3

/-- An arithmetic-geometric mean inequality in `ℝ≥0∞`. -/
theorem enorm_le_mul_add_inv_mul_of_sq_le {X H u c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞)
    (h : X ^ 2 ≤ H * u ^ 2) : X ≤ c * H + c⁻¹ * u ^ 2 := by
  have h1 : (c * H) * (c⁻¹ * u ^ 2) = H * u ^ 2 := by
    calc _ = (c * c⁻¹) * (H * u ^ 2) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hc0 hct, one_mul]
  have h2 : X ^ 2 ≤ (c * H + c⁻¹ * u ^ 2) ^ 2 := by
    calc X ^ 2 ≤ H * u ^ 2 := h
      _ = (c * H) * (c⁻¹ * u ^ 2) := h1.symm
      _ ≤ (c * H + c⁻¹ * u ^ 2) * (c * H + c⁻¹ * u ^ 2) :=
        mul_le_mul' (le_self_add : c * H ≤ c * H + c⁻¹ * u ^ 2)
          (le_add_self : c⁻¹ * u ^ 2 ≤ c * H + c⁻¹ * u ^ 2)
      _ = _ := (sq _).symm
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2

/-- A random point is within `a` of one of the first `K + 1` points of a dense sequence, except on
a set of measure `≤ ε`, for suitable `K`. -/
theorem exists_measure_net_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {B : Ω → E} (hB : Measurable B) (D : ℕ → E) (hD : DenseRange D) {a : ℝ} (ha : 0 < a)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : ℕ, P {ω | ∀ i ≤ K, a ≤ ‖B ω - D i‖} ≤ ε := by
  let S : ℕ → Set Ω := fun K => {ω | ∀ i ≤ K, a ≤ ‖B ω - D i‖}
  have hm : ∀ K, MeasurableSet (S K) := fun K => by
    have : S K = ⋂ i ∈ Finset.range (K + 1), {ω | a ≤ ‖B ω - D i‖} := by
      ext ω; simp [S]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ => measurableSet_le measurable_const
      (hB.sub_const _).norm
  have hanti : Antitone S := fun K K' h ω hω i hi => hω i (hi.trans h)
  have hint : ⋂ K, S K = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨i, hi⟩ := hD.exists_dist_lt (B ω) ha
    have := Set.mem_iInter.1 hω i i le_rfl
    rw [← dist_eq_norm] at this
    linarith [dist_comm (B ω) (D i)]
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun K => (hm K).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hint, measure_empty] at ht
  exact (ht.eventually (gt_mem_nhds hε)).exists.imp fun K hK => hK.le

/-- `L²`-convergence gives eventual bounds on the lower integral of the square. -/
theorem eventually_lintegral_enorm_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → E} (hm : ∀ n, AEStronglyMeasurable (f n) P)
    (h : Tendsto (fun n => eLpNorm (f n) 2 P) atTop (𝓝 0)) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P ≤ ε := by
  have h2 : Tendsto (fun n => eLpNorm (f n) 2 P ^ 2) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_pow 2).tendsto 0).comp h
    rw [zero_pow two_ne_zero] at this
    exact this
  filter_upwards [h2.eventually (gt_mem_nhds hε)] with n hn
  refine le_trans (le_of_eq ?_) hn.le
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f n) (μ := P) (p := 2) two_ne_zero (hm n)
  simpa [ENNReal.rpow_two] using this.symm

/-- `L²`-convergence gives eventual bounds on the lower integral of the norm. -/
theorem eventually_lintegral_enorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → E} (hm : ∀ n, AEStronglyMeasurable (f n) P)
    (h : Tendsto (fun n => eLpNorm (f n) 2 P) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫⁻ ω, ‖f n ω‖ₑ ∂P ≤ ε := by
  filter_upwards [(tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => eLpNorm_le_eLpNorm_of_exponent_le
      (f := f n) (by norm_num) : ∀ n, eLpNorm (f n) 1 P ≤ eLpNorm (f n) 2 P)).eventually
    (gt_mem_nhds hε)] with n hn
  rw [← eLpNorm_one_eq_lintegral_enorm (hm n)]
  exact hn.le

/-- Measurable functions with lower integrals `≤ 2⁻ʲ c` tend to `0` almost surely. -/
theorem ae_tendsto_zero_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ≥0∞} (hU : ∀ j, Measurable (U j)) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ j, ∫⁻ ω, U j ω ∂P ≤ ((2 : ℝ≥0∞) ^ j)⁻¹ * c) :
    ∀ᵐ ω ∂P, Tendsto (fun j => U j ω) atTop (𝓝 0) := by
  have hs : ∫⁻ ω, ∑' j, U j ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun j => (hU j).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    simp_rw [ENNReal.inv_pow]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top (by norm_num) hc
  filter_upwards [ae_lt_top (Measurable.tsum hU) hs] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

end MatrixChaos
