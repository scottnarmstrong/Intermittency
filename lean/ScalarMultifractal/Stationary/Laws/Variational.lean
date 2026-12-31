module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.PiNat

/-! # The variational bound of the relative entropy (Section 10b.1, Step 7)

Source: `sections/10b-heights.tex:44`. The relative entropy of `μ` with respect to `ν` is at most `C` as soon
as `∫ g dμ ≤ log ∫ e^g dν + C` for all bounded measurable `g`. On a Polish space it is enough to test with
one sequence of bounded continuous functions, which does not depend on the two laws. -/

public section

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace ScalarMultifractal.Stationary

section Measurable

variable {E : Type*} [MeasurableSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {C : ℝ}

private theorem ac_of_forall_bounded (h : ∀ g : E → ℝ, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
    ∫ x, g x ∂μ ≤ Real.log (∫ x, Real.exp (g x) ∂ν) + C) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hν ↦ ?_
  by_contra hne
  have hpos : 0 < μ.real S := ENNReal.toReal_pos hne (measure_ne_top _ _)
  have h1 (t : ℝ) : t * μ.real S ≤ C := by
    have h2 := h (S.indicator fun _ ↦ t) (measurable_const.indicator hS) ⟨|t|, fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx]⟩
    have h3 : ∫ x, Real.exp (S.indicator (fun _ ↦ t) x) ∂ν = 1 := by
      rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ))
        ((measure_eq_zero_iff_ae_notMem.1 hν).mono fun x hx ↦ by simp [hx])]
      simp
    rwa [h3, Real.log_one, zero_add, integral_indicator_const _ hS, smul_eq_mul, mul_comm] at h2
  have h4 := h1 ((C + 1) / μ.real S)
  rw [div_mul_cancel₀ _ hpos.ne'] at h4
  linarith

/-- The density cut off at the levels `e^{-N}` and `e^N`. -/
private noncomputable def cut (N r : ℝ) : ℝ := max (Real.exp (-N)) (min (Real.exp N) r)

private theorem abs_log_cut_le {N : ℝ} (hN : 0 ≤ N) (r : ℝ) : |Real.log (cut N r)| ≤ N := by
  have h1 : Real.exp (-N) ≤ cut N r := le_max_left _ _
  have h2 : cut N r ≤ Real.exp N := max_le (Real.exp_le_exp.2 (by linarith)) (min_le_left _ _)
  have h0 := (Real.exp_pos _).trans_le h1
  exact abs_le.2 ⟨(Real.le_log_iff_exp_le h0).2 h1, (Real.log_le_iff_le_exp h0).2 h2⟩

private theorem cut_nonneg_aux {N r : ℝ} (hN : 1 ≤ N) (hr : 0 ≤ r) : 0 ≤ r * Real.log (cut N r) + 1 - r := by
  have hNN : Real.exp (-N) ≤ Real.exp N := Real.exp_le_exp.2 (by linarith)
  rcases le_or_gt r (Real.exp (-N)) with h1 | h1
  · rw [cut, min_eq_right (h1.trans hNN), max_eq_left h1, Real.log_exp]
    have h2 : (N + 1) * r ≤ Real.exp N * Real.exp (-N) :=
      mul_le_mul (Real.add_one_le_exp N) h1 hr (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    linarith
  · rcases le_or_gt r (Real.exp N) with h2 | h2
    · rw [cut, min_eq_right h2, max_eq_right h1.le]
      exact klFun_nonneg hr
    · rw [cut, min_eq_left h2.le, max_eq_right hNN, Real.log_exp]
      nlinarith

/-- **The variational bound of the relative entropy**: a bound for all bounded test functions bounds the
relative entropy. -/
theorem klDiv_le_of_forall_bounded (h : ∀ g : E → ℝ, Measurable g → (∃ M, ∀ x, |g x| ≤ M) →
    ∫ x, g x ∂μ ≤ Real.log (∫ x, Real.exp (g x) ∂ν) + C) : klDiv μ ν ≤ ENNReal.ofReal C := by
  have hac := ac_of_forall_bounded h
  let r (x : E) : ℝ := (μ.rnDeriv ν x).toReal
  have hrm : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hr0 (x : E) : 0 ≤ r x := ENNReal.toReal_nonneg
  have hri : Integrable r ν := Measure.integrable_toReal_rnDeriv
  have hr1 : ∫ x, r x ∂ν = 1 := (Measure.integral_toReal_rnDeriv hac).trans probReal_univ
  let N (n : ℕ) : ℝ := n + 1
  have hN (n : ℕ) : 1 ≤ N n := le_add_of_nonneg_left n.cast_nonneg
  let g (n : ℕ) (x : E) : ℝ := Real.log (cut (N n) (r x))
  have hcm (n : ℕ) : Measurable fun x ↦ cut (N n) (r x) := measurable_const.max (measurable_const.min hrm)
  have hgm (n : ℕ) : Measurable (g n) := Real.measurable_log.comp (hcm n)
  have hgN (n : ℕ) (x : E) : |g n x| ≤ N n := abs_log_cut_le (zero_le_one.trans (hN n)) _
  have hgi (n : ℕ) : Integrable (g n) μ :=
    .of_bound (hgm n).aestronglyMeasurable (N n) (.of_forall fun x ↦ hgN n x)
  have hexp (n : ℕ) : ∫ x, Real.exp (g n x) ∂ν ≤ 1 + Real.exp (-N n) := by
    have hc (x : E) : Real.exp (g n x) = cut (N n) (r x) :=
      Real.exp_log ((Real.exp_pos _).trans_le (le_max_left _ _))
    have h2 : ∫ x, (r x + Real.exp (-N n)) ∂ν = 1 + Real.exp (-N n) := by
      rw [integral_add hri (integrable_const _), hr1, integral_const, probReal_univ, one_smul]
    rw [← h2]
    refine integral_mono_of_nonneg (.of_forall fun x ↦ (Real.exp_pos _).le) (hri.add (integrable_const _))
      (.of_forall fun x ↦ ?_)
    change Real.exp (g n x) ≤ r x + Real.exp (-N n)
    rw [hc]
    exact max_le (le_add_of_nonneg_left (hr0 x))
      ((min_le_right _ _).trans (le_add_of_nonneg_right (Real.exp_pos _).le))
  have hbd (n : ℕ) : ∫ x, g n x ∂μ ≤ Real.exp (-N n) + C := by
    refine (h (g n) (hgm n) ⟨N n, hgN n⟩).trans (add_le_add_left ?_ C)
    have hpos : 0 < ∫ x, Real.exp (g n x) ∂ν := integral_exp_pos
      (.of_bound (hgm n).exp.aestronglyMeasurable (Real.exp (N n)) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hgN n x))))
    refine (Real.log_le_sub_one_of_pos hpos).trans ?_
    linarith [hexp n]
  let H (n : ℕ) (x : E) : ℝ := r x * g n x + 1 - r x
  have hHi (n : ℕ) : Integrable (fun x ↦ r x * g n x) ν := (integrable_rnDeriv_smul_iff hac).2 (hgi n)
  have hHi1 (n : ℕ) : Integrable (fun x ↦ r x * g n x + 1) ν := (hHi n).add (integrable_const 1)
  have hHi2 (n : ℕ) : Integrable (H n) ν := (hHi1 n).sub hri
  have hHI (n : ℕ) : ∫ x, H n x ∂ν = ∫ x, g n x ∂μ := by
    have h3 : ∫ x, r x * g n x ∂ν = ∫ x, g n x ∂μ := integral_rnDeriv_smul hac
    simp only [H]
    rw [integral_sub (hHi1 n) hri, integral_add (hHi n) (integrable_const _), hr1, h3,
      integral_const, probReal_univ, one_smul, add_sub_cancel_right]
  have hlim (x : E) : Tendsto (fun n ↦ ENNReal.ofReal (H n x)) atTop (𝓝 (ENNReal.ofReal (klFun (r x)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.congr' ?_)
    rcases (hr0 x).eq_or_lt with h0 | h0
    · exact .of_forall fun n ↦ by simp [H, ← h0, klFun_apply]
    · have hNt : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp hNt).eventually (gt_mem_nhds h0),
        (Real.tendsto_exp_atTop.comp hNt).eventually_ge_atTop (r x)] with n h1 h2
      have h3 : cut (N n) (r x) = r x := by
        have h2' : r x ≤ Real.exp (N n) := h2
        rw [cut, min_eq_right h2']
        exact max_eq_right h1.le
      simp only [H, g, h3, klFun_apply]
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc ∫⁻ x, ENNReal.ofReal (klFun (r x)) ∂ν = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (H n x)) atTop ∂ν :=
        lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (H n x) ∂ν) atTop := lintegral_liminf_le fun n ↦
        (((hrm.mul (hgm n)).add_const 1).sub hrm).ennreal_ofReal
    _ ≤ liminf (fun n ↦ ENNReal.ofReal (Real.exp (-N n) + C)) atTop := by
        refine liminf_le_liminf (.of_forall fun n ↦ ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hHi2 n)
          (.of_forall fun x ↦ cut_nonneg_aux (hN n) (hr0 x))]
        exact ENNReal.ofReal_le_ofReal ((hHI n).trans_le (hbd n))
    _ = ENNReal.ofReal C := by
        refine Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
        have hNt : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hNt).add_const C

end Measurable

private theorem exp_le_exp_add {a b M : ℝ} (ha : a ≤ M) : Real.exp a ≤ Real.exp b + Real.exp M * |b - a| := by
  have h1 := Real.add_one_le_exp (b - a)
  have h2 : Real.exp a * Real.exp (b - a) = Real.exp b := by rw [← Real.exp_add, add_sub_cancel]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
  have h4 : Real.exp a * |b - a| ≤ Real.exp M * |b - a| :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) (abs_nonneg _)
  have h5 : Real.exp a * -|b - a| ≤ Real.exp a * (b - a) :=
    mul_le_mul_of_nonneg_left (neg_abs_le _) (Real.exp_pos a).le
  linarith

/-- The variational inequality for `g` follows from the ones for approximations of `g` in the mean. -/
private theorem variational_of_approx {E : Type*} [MeasurableSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C M : ℝ} {g : E → ℝ} (hg : Measurable g) (hM : ∀ x, |g x| ≤ M)
    (h : ∀ ε > 0, ∃ c : E → ℝ, Measurable c ∧ (∀ x, |c x| ≤ M) ∧ ∫ x, |g x - c x| ∂μ ≤ ε ∧
      ∫ x, |g x - c x| ∂ν ≤ ε ∧ ∫ x, c x ∂μ ≤ Real.log (∫ x, Real.exp (c x) ∂ν) + C) :
    ∫ x, g x ∂μ ≤ Real.log (∫ x, Real.exp (g x) ∂ν) + C := by
  have hi (κ : Measure E) [IsProbabilityMeasure κ] {c : E → ℝ} (hc : Measurable c) (hcM : ∀ x, |c x| ≤ M) :
      Integrable c κ := .of_bound hc.aestronglyMeasurable M (.of_forall hcM)
  have hie {c : E → ℝ} (hc : Measurable c) (hcM : ∀ x, |c x| ≤ M) : Integrable (fun x ↦ Real.exp (c x)) ν :=
    .of_bound hc.exp.aestronglyMeasurable (Real.exp M) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hcM x)))
  set a := ∫ x, Real.exp (g x) ∂ν
  have ha : 0 < a := integral_exp_pos (hie hg hM)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set B := 1 + Real.exp M / a
  have hB : 0 < B := by positivity
  obtain ⟨c, hc, hcM, h1, h2, h3⟩ := h (δ / B) (div_pos hδ hB)
  have h4 : ∫ x, g x ∂μ ≤ ∫ x, c x ∂μ + δ / B := by
    have h5 : ∫ x, g x ∂μ - ∫ x, c x ∂μ ≤ ∫ x, |g x - c x| ∂μ := by
      rw [← integral_sub (hi μ hg hM) (hi μ hc hcM)]
      exact (le_abs_self _).trans abs_integral_le_integral_abs
    linarith
  have h6 : ∫ x, Real.exp (c x) ∂ν ≤ a + Real.exp M * (δ / B) := by
    have h7 : Integrable (fun x ↦ Real.exp M * |g x - c x|) ν :=
      ((hi ν hg hM).sub (hi ν hc hcM)).abs.const_mul _
    refine (integral_mono (hie hc hcM) ((hie hg hM).add h7) fun x ↦
      exp_le_exp_add ((le_abs_self _).trans (hcM x))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hie hg hM) h7, integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) _
  have h8 : Real.log (∫ x, Real.exp (c x) ∂ν) ≤ Real.log a + Real.exp M / a * (δ / B) := by
    refine (Real.log_le_log (integral_exp_pos (hie hc hcM)) h6).trans ?_
    have h9 : a + Real.exp M * (δ / B) = a * (1 + Real.exp M / a * (δ / B)) := by
      field_simp
    have h10 : 0 < 1 + Real.exp M / a * (δ / B) := by positivity
    rw [h9, Real.log_mul ha.ne' h10.ne']
    linarith [Real.log_le_sub_one_of_pos h10]
  have h11 : δ / B + Real.exp M / a * (δ / B) = δ := by
    rw [← one_add_mul]
    exact mul_div_cancel₀ δ hB.ne'
  linarith

/-- **A sequence of test functions for the relative entropy.** -/
theorem exists_seq_klDiv_le (Y : Type*) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    ∃ f : ℕ → Y →ᵇ ℝ, ∀ (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (C : ℝ),
      (∀ i, ∫ y, f i y ∂μ ≤ Real.log (∫ y, Real.exp (f i y) ∂ν) + C) → klDiv μ ν ≤ ENNReal.ofReal C := by
  let := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
  have hem : MeasurableEmbedding e := he.continuous.measurableEmbedding he.injective
  let c := TopologicalSpace.denseSeq C(ℕ → I, ℝ)
  refine ⟨fun i ↦ (BoundedContinuousFunction.mkOfCompact (c i)).compContinuous ⟨e, he.continuous⟩,
    fun μ ν _ _ C h ↦ klDiv_le_of_forall_bounded fun g hg ⟨M, hM⟩ ↦ ?_⟩
  replace h (i : ℕ) : ∫ y, c i (e y) ∂μ ≤ Real.log (∫ y, Real.exp (c i (e y)) ∂ν) + C := h i
  have hcont (b : C(ℕ → I, ℝ)) : ∫ y, b (e y) ∂μ ≤ Real.log (∫ y, Real.exp (b (e y)) ∂ν) + C := by
    have hm (b : C(ℕ → I, ℝ)) : Measurable fun y ↦ b (e y) := (b.continuous.comp he.continuous).measurable
    refine variational_of_approx (M := ‖b‖ + 1) (hm b) (fun y ↦ (b.norm_coe_le_norm _).trans (by linarith))
      fun ε hε ↦ ?_
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq C(ℕ → I, ℝ)) b
      (min ε 1) (lt_min hε one_pos) |>.imp fun _ h ↦ h.symm
    have hi' : dist (c i) b < min ε 1 := hi
    have h1 (y : Y) : |b (e y) - c i (e y)| ≤ ε := by
      rw [abs_sub_comm]
      exact ((ContinuousMap.dist_apply_le_dist (f := c i) (g := b) (e y)).trans hi'.le).trans (min_le_left _ _)
    have h2 (κ : Measure Y) [IsProbabilityMeasure κ] : ∫ y, |b (e y) - c i (e y)| ∂κ ≤ ε := by
      refine (integral_mono_of_nonneg (.of_forall fun y ↦ abs_nonneg _) (integrable_const ε)
        (.of_forall h1)).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    refine ⟨fun y ↦ c i (e y), hm _, fun y ↦ ((c i).norm_coe_le_norm _).trans ?_, h2 μ, h2 ν, h i⟩
    have h3 := norm_le_norm_add_norm_sub' (c i) b
    rw [← dist_eq_norm] at h3
    linarith [min_le_right ε 1]
  obtain ⟨g', hg', hgg⟩ := hem.exists_measurable_extend hg fun _ ↦ inferInstance
  have hM0 : 0 ≤ M := by
    obtain ⟨y⟩ := (inferInstance : (ae μ).NeBot).nonempty
    exact (abs_nonneg _).trans (hM y)
  let κ : Measure (ℕ → I) := (μ + ν).map e
  let T (t : ℝ) : ℝ := max (-M) (min M t)
  have hTc : Continuous T := by fun_prop
  have hT (t : ℝ) : |T t| ≤ M := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hTT (s t : ℝ) (hs : |s| ≤ M) : |s - T t| ≤ |s - t| := by
    have h1 : T s = s := by
      simp only [T]
      rw [min_eq_right (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
    have h2 := abs_max_sub_max_le_abs (min M s) (min M t) (-M)
    have h3 := abs_min_sub_min_le_max M s M t
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h3
    rw [max_comm, max_comm _ (-M)] at h2
    have h4 := h2.trans h3
    change |T s - T t| ≤ _ at h4
    rwa [h1] at h4
  have hgi : Integrable (fun z ↦ T (g' z)) κ :=
    .of_bound (hTc.measurable.comp hg').aestronglyMeasurable M (.of_forall fun z ↦ hT _)
  refine variational_of_approx hg hM fun ε hε ↦ ?_
  obtain ⟨b, hb, hbi⟩ := hgi.exists_boundedContinuous_integral_sub_le hε
  let b' : C(ℕ → I, ℝ) := ⟨fun z ↦ T (b z), hTc.comp b.continuous⟩
  have hge (y : Y) : T (g' (e y)) = g y := by
    have h1 : g' (e y) = g y := congrFun hgg y
    simp only [T, h1]
    rw [min_eq_right (abs_le.1 (hM y)).2, max_eq_right (abs_le.1 (hM y)).1]
  have hsum : ∫ y, |g y - b (e y)| ∂(μ + ν) ≤ ε := by
    rw [hem.integral_map] at hb
    simpa only [hge, Real.norm_eq_abs] using hb
  have hint : Integrable (fun y ↦ |g y - b (e y)|) (μ + ν) := by
    have h1 := (hem.integrable_map_iff.1 (hgi.sub hbi)).abs
    refine h1.congr (.of_forall fun y ↦ ?_)
    simp [hge]
  have hle (ι : Measure Y) (hι : ι ≤ μ + ν) : ∫ y, |g y - b' (e y)| ∂ι ≤ ε :=
    (integral_mono_of_nonneg (.of_forall fun y ↦ abs_nonneg _) (hint.mono_measure hι)
      (.of_forall fun y ↦ hTT _ _ (hM y))).trans
      ((integral_mono_measure hι (.of_forall fun y ↦ abs_nonneg _) hint).trans hsum)
  exact ⟨fun y ↦ b' (e y), (b'.continuous.comp he.continuous).measurable, fun y ↦ hT _,
    hle μ (Measure.le_add_right le_rfl), hle ν (Measure.le_add_left le_rfl), hcont b'⟩

end ScalarMultifractal.Stationary
