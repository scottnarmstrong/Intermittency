module

public import ScalarMultifractal.One.Pair.Stationary
public import Mathlib.Topology.Instances.EReal.Lemmas
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Pair.Ergodic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # A recurrent state with exact cylinder dimension (Section 14.1, Step 4)

Source: `sections/10b-heights.tex` and `sections/14b-one.tex:150-157`. If the states of a law `P` of
addresses return to a closed set `F` at a positive proportion of the scales, then a stationary limit
charges `F`, and the ergodic theorem for `-log p(β₀)` gives a state `p ∈ F` for which
`-n⁻¹ log p(β₀, …, β_{n-1})` converges for `p`-almost every `β`. -/

public section

open MeasureTheory Filter Topology Set PiNat ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.One.Pair

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A]

/-- The information of the first digit. -/
private noncomputable def info (x : ProbabilityMeasure (ℕ → A) × (ℕ → A)) : ℝ :=
  -Real.log ((x.1 : Measure (ℕ → A)).real (cylinder x.2 1))

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
private theorem cylinder_one (β : ℕ → A) : cylinder β 1 = cylinder (fun _ ↦ β 0) 1 :=
  mem_cylinder_iff_eq.1 <| mem_cylinder_iff.2 fun i hi ↦ by rw [Nat.lt_one_iff.1 hi]

private theorem measurable_info : Measurable (info (A := A)) := by
  have h : Measurable fun x : ProbabilityMeasure (ℕ → A) × A ↦
      (x.1 : Measure (ℕ → A)) (cylinder (fun _ ↦ x.2) 1) :=
    measurable_from_prod_countable_left fun a ↦
      (Measure.measurable_coe (measurableSet_cylinder _ _)).comp measurable_subtype_coe
  have h' : Measurable fun x : ProbabilityMeasure (ℕ → A) × (ℕ → A) ↦
      (x.1 : Measure (ℕ → A)) (cylinder x.2 1) := by
    have := h.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd) :
      Measurable fun x : ProbabilityMeasure (ℕ → A) × (ℕ → A) ↦ (x.1, x.2 0))
    rwa [show (fun x : ProbabilityMeasure (ℕ → A) × A ↦
        (x.1 : Measure (ℕ → A)) (cylinder (fun _ ↦ x.2) 1)) ∘ (fun x ↦ (x.1, x.2 0)) =
      fun x : ProbabilityMeasure (ℕ → A) × (ℕ → A) ↦ (x.1 : Measure (ℕ → A)) (cylinder x.2 1) from
      funext fun x ↦ congrArg _ (cylinder_one x.2).symm] at this
  exact (Real.measurable_log.comp h'.ennreal_toReal).neg

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
private theorem info_nonneg (x : ProbabilityMeasure (ℕ → A) × (ℕ → A)) : 0 ≤ info x :=
  neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)

private theorem lintegral_info_le (p : ProbabilityMeasure (ℕ → A)) :
    ∫⁻ β, ENNReal.ofReal (info (p, β)) ∂(p : Measure (ℕ → A)) ≤ Fintype.card A := by
  classical
  let r (β : ℕ → A) : A := β 0
  have hr : Measurable r := measurable_pi_apply 0
  have hc (β : ℕ → A) : cylinder β 1 = r ⁻¹' {β 0} := by
    ext γ
    simp only [mem_cylinder_iff, mem_preimage, mem_singleton_iff, r]
    exact ⟨fun h ↦ h 0 one_pos, fun h i hi ↦ by rwa [Nat.lt_one_iff.1 hi]⟩
  let G (a : A) : ℝ≥0∞ := ENNReal.ofReal (-Real.log ((p : Measure (ℕ → A)).real (r ⁻¹' {a})))
  have h1 : ∫⁻ β, ENNReal.ofReal (info (p, β)) ∂(p : Measure (ℕ → A)) =
      ∫⁻ β, G (r β) ∂(p : Measure (ℕ → A)) :=
    lintegral_congr fun β ↦ by simp only [info, G, hc]; rfl
  rw [h1, ← lintegral_map (measurable_of_countable G) hr, lintegral_fintype]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun a _ ↦ ?_).trans (by simp)
  rw [Measure.map_apply hr (measurableSet_singleton a), ← ofReal_measureReal,
    ← ENNReal.ofReal_mul' measureReal_nonneg]
  refine ENNReal.ofReal_le_one.2 ?_
  have := Real.negMulLog_le_one_sub_self (measureReal_nonneg (μ := (p : Measure (ℕ → A)))
    (s := r ⁻¹' {a}))
  have h0 := measureReal_nonneg (μ := (p : Measure (ℕ → A))) (s := r ⁻¹' {a})
  rw [Real.negMulLog] at this
  linarith

private theorem integrable_info (R : ProbabilityMeasure (ProbabilityMeasure (ℕ → A))) :
    Integrable info ((R : Measure (ProbabilityMeasure (ℕ → A))).compProd (stateKernel A)) := by
  refine ⟨measurable_info.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall info_nonneg),
    Measure.lintegral_compProd measurable_info.ennreal_ofReal]
  refine (lintegral_mono fun p ↦ lintegral_info_le p).trans_lt ?_
  simp

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
private theorem shift_zero (β : ℕ → A) : shift 0 β = β := funext fun k ↦ by simp only [shift, zero_add]

private theorem tail_zero (p : ProbabilityMeasure (ℕ → A)) (β : ℕ → A) : tail p 0 β = p := by
  have h1 : (p : Measure (ℕ → A)) (cylinder β 0) = 1 := by rw [cylinder_zero, measure_univ]
  refine Subtype.ext (Measure.ext fun E hE ↦ ?_)
  refine (tail_apply (h1 ▸ one_ne_zero) hE).trans ?_
  rw [h1, inv_one, one_mul, cylinder_zero, univ_inter]
  exact congrArg _ (Set.ext fun β ↦ by rw [mem_preimage, shift_zero])

private theorem iterate_step {p : ProbabilityMeasure (ℕ → A)} {β : ℕ → A}
    (h : ∀ n, (p : Measure (ℕ → A)) (cylinder β n) ≠ 0) (k : ℕ) :
    step^[k] (p, β) = (tail p k β, shift k β) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, tail_zero, shift_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_apply, tail_tail (h _)]
    exact Prod.ext rfl (funext fun i ↦ by simp only [shift, add_assoc])

private theorem birkhoffSum_info {p : ProbabilityMeasure (ℕ → A)} {β : ℕ → A}
    (h : ∀ n, (p : Measure (ℕ → A)) (cylinder β n) ≠ 0) (n : ℕ) :
    birkhoffSum step info n (p, β) = -Real.log ((p : Measure (ℕ → A)).real (cylinder β n)) := by
  have hne (n : ℕ) : (p : Measure (ℕ → A)).real (cylinder β n) ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨h n, measure_ne_top _ _⟩
  induction n with
  | zero => simp [birkhoffSum_zero]
  | succ n ih =>
    rw [birkhoffSum_succ, Pi.add_apply, Function.comp_apply, ih, iterate_step h, info]
    have : (tail p n β : Measure (ℕ → A)).real (cylinder (shift n β) 1) =
        ((p : Measure (ℕ → A)).real (cylinder β n))⁻¹ *
          (p : Measure (ℕ → A)).real (cylinder β (n + 1)) := by
      rw [measureReal_def, tail_cylinder (h n), ENNReal.toReal_mul, ENNReal.toReal_inv]
      rfl
    rw [this, Real.log_mul (inv_ne_zero (hne n)) (hne _), Real.log_inv]
    ring

/-- The averaged law of the first `m` states. -/
private noncomputable def meanLaw (P : ProbabilityMeasure (ℕ → A)) (m : ℕ) (hm : m ≠ 0) :
    ProbabilityMeasure (ProbabilityMeasure (ℕ → A)) :=
  ⟨(m : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range m, (P : Measure (ℕ → A)).map (tail P j), ⟨by
    have (j : ℕ) : (P : Measure (ℕ → A)).map (tail P j) univ = 1 := by
      rw [Measure.map_apply (continuous_tail P j).measurable .univ, preimage_univ, measure_univ]
    rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_congr rfl fun j _ ↦ this j]
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hm) (ENNReal.natCast_ne_top m)]⟩⟩

private theorem integral_meanLaw (P : ProbabilityMeasure (ℕ → A)) (m : ℕ) (hm : m ≠ 0)
    (f : ProbabilityMeasure (ℕ → A) →ᵇ ℝ) :
    ∫ p, f p ∂(meanLaw P m hm : Measure (ProbabilityMeasure (ℕ → A))) =
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ∫ α, f (tail P j α) ∂(P : Measure (ℕ → A)) := by
  have h (j : ℕ) : IsFiniteMeasure ((P : Measure (ℕ → A)).map (tail P j)) := inferInstance
  change ∫ p, f p ∂((m : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range m, (P : Measure (ℕ → A)).map (tail P j)) = _
  rw [integral_smul_measure, integral_finsetSum_measure fun j _ ↦ f.integrable _,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ integral_map (continuous_tail P j).aemeasurable
    f.continuous.measurable.aestronglyMeasurable

private theorem meanLaw_apply (P : ProbabilityMeasure (ℕ → A)) (m : ℕ) (hm : m ≠ 0)
    {F : Set (ProbabilityMeasure (ℕ → A))} (hF : MeasurableSet F) :
    (meanLaw P m hm : Measure (ProbabilityMeasure (ℕ → A))) F =
      (m : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range m, (P : Measure (ℕ → A)) (tail P j ⁻¹' F) := by
  change ((m : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range m, (P : Measure (ℕ → A)).map (tail P j)) F = _
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Measure.map_apply (continuous_tail P j).measurable hF

open Classical in
/-- The averaged laws charge `F` when the states return to `F`. -/
private theorem le_two_mul_sum (P : ProbabilityMeasure (ℕ → A)) {F : Set (ProbabilityMeasure (ℕ → A))}
    (hF : MeasurableSet F) {H B : ℕ} (hB : B < H) (k : ℕ) :
    k * (P : Measure (ℕ → A)) {α | k ≤ 2 * {j ∈ Finset.range k | tail P (j * H + B) α ∈ F}.card} ≤
      2 * ∑ j ∈ Finset.range (k * H), (P : Measure (ℕ → A)) (tail P j ⁻¹' F) := by
  have hm (j : ℕ) : MeasurableSet (tail P j ⁻¹' F) := (continuous_tail P j).measurable hF
  let e : ℕ ↪ ℕ := ⟨fun j ↦ j * H + B, fun i j h ↦
    Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hB) (Nat.add_right_cancel h)⟩
  have hsub : (Finset.range k).map e ⊆ Finset.range (k * H) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hx
    refine Finset.mem_range.2 ?_
    have : (j + 1) * H ≤ k * H := Nat.mul_le_mul_right H (Finset.mem_range.1 hj)
    change j * H + B < k * H
    lia
  calc k * (P : Measure (ℕ → A)) {α | k ≤ 2 * {j ∈ Finset.range k | tail P (j * H + B) α ∈ F}.card}
    _ ≤ ∫⁻ α, 2 * ∑ j ∈ Finset.range k, (tail P (j * H + B) ⁻¹' F).indicator 1 α
        ∂(P : Measure (ℕ → A)) := by
      refine le_trans (mul_le_mul_right (measure_mono fun α hα ↦ ?_) _)
        (mul_meas_ge_le_lintegral₀ (Measurable.aemeasurable ?_) _)
      · change k ≤ 2 * {j ∈ Finset.range k | tail P (j * H + B) α ∈ F}.card at hα
        change (k : ℝ≥0∞) ≤ 2 * ∑ j ∈ Finset.range k, (tail P (j * H + B) ⁻¹' F).indicator 1 α
        simp only [indicator_apply, mem_preimage, Pi.one_apply, Finset.sum_boole]
        exact_mod_cast hα
      · exact (Finset.measurable_fun_sum _ fun j _ ↦ measurable_one.indicator (hm _)).const_mul _
    _ = 2 * ∑ j ∈ Finset.range k, (P : Measure (ℕ → A)) (tail P (j * H + B) ⁻¹' F) := by
      rw [lintegral_const_mul _
        (Finset.measurable_fun_sum _ fun j _ ↦ measurable_one.indicator (hm _)),
        lintegral_finsetSum _ fun j _ ↦ measurable_one.indicator (hm _)]
      simp only [lintegral_indicator_one (hm _)]
    _ = 2 * ∑ j ∈ (Finset.range k).map e, (P : Measure (ℕ → A)) (tail P j ⁻¹' F) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum_of_subset hsub) _

open Classical in
/-- **A recurrent state with exact cylinder dimension.** If `P`-almost surely at least half of the
states at the scales `jH + B`, `j < k`, lie in the closed set `F` for all large `k`, then some
`p ∈ F` has `-n⁻¹ log p(β₀ … β_{n-1})` convergent for `p`-almost every `β`. -/
theorem exists_state_tendsto (P : ProbabilityMeasure (ℕ → A)) {F : Set (ProbabilityMeasure (ℕ → A))}
    (hF : IsClosed F) {H B : ℕ} (hB : B < H)
    (h : ∀ᵐ α ∂(P : Measure (ℕ → A)), ∀ᶠ k : ℕ in atTop,
      k ≤ 2 * {j ∈ Finset.range k | tail P (j * H + B) α ∈ F}.card) :
    ∃ p ∈ F, ∀ᵐ β ∂(p : Measure (ℕ → A)), ∃ l : EReal,
      Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ * -Real.log ((p : Measure (ℕ → A)).real (cylinder β n)) : ℝ) :
        EReal)) atTop (𝓝 l) := by
  have hH : 0 < H := Nat.zero_lt_of_lt hB
  let m (k : ℕ) : ℕ := (k + 1) * H
  have hm (k : ℕ) : m k ≠ 0 := (Nat.mul_pos k.succ_pos hH).ne'
  have hmt : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hH)) tendsto_id
  let R (k : ℕ) := meanLaw P (m k) (hm k)
  -- the averaged laws charge `F`
  let S (k : ℕ) : Set (ℕ → A) := {α | k ≤ 2 * {j ∈ Finset.range k | tail P (j * H + B) α ∈ F}.card}
  have hSm (k : ℕ) : MeasurableSet (S k) := by
    have : Measurable fun α ↦ {j ∈ Finset.range k | tail P (j * H + B) α ∈ F}.card :=
      measurable_card_filter _ (E := fun j ↦ {α | tail P (j * H + B) α ∈ F})
        fun j _ ↦ (continuous_tail P _).measurable hF.measurableSet
    exact measurableSet_le measurable_const (this.const_mul 2)
  have hS : Tendsto (fun k ↦ (P : Measure (ℕ → A)) (S k)) atTop (𝓝 1) := by
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := (P : Measure (ℕ → A)))
      atTop MeasurableSet.univ hSm (h.mono fun α hα ↦ hα.mono fun k hk ↦ iff_of_true hk (mem_univ α))
    rwa [measure_univ] at this
  have hc : ∀ᶠ k in atTop, (4 * H : ℝ≥0∞)⁻¹ ≤ (R k : Measure (ProbabilityMeasure (ℕ → A))) F := by
    have h2 : ∀ᶠ k in atTop, (2 : ℝ≥0∞)⁻¹ < (P : Measure (ℕ → A)) (S (k + 1)) :=
      (hS.comp (tendsto_add_atTop_nat 1)).eventually_const_lt (by simp)
    refine h2.mono fun k hk ↦ ?_
    rw [meanLaw_apply P _ _ hF.measurableSet, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 (hm k))) (.inl (ENNReal.natCast_ne_top _))]
    have h1 := le_two_mul_sum P hF.measurableSet hB (k + 1)
    have h3 : ((k + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ≤
        2 * ∑ j ∈ Finset.range (m k), (P : Measure (ℕ → A)) (tail P j ⁻¹' F) :=
      (mul_le_mul_right hk.le _).trans h1
    have hH' : (H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hH.ne'
    calc (4 * H : ℝ≥0∞)⁻¹ * (m k : ℕ) = 2⁻¹ * (((k + 1 : ℕ) : ℝ≥0∞) * 2⁻¹) := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (.inl (by simp)) (.inl (ENNReal.mul_ne_top (by simp) (by simp))),
            ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), Nat.cast_mul]
          calc _ = 2⁻¹ * (((k + 1 : ℕ) : ℝ≥0∞) * 2⁻¹) * ((H : ℝ≥0∞)⁻¹ * H) := by ring
            _ = _ := by rw [ENNReal.inv_mul_cancel hH' (ENNReal.natCast_ne_top _), mul_one]
      _ ≤ 2⁻¹ * (2 * ∑ j ∈ Finset.range (m k), (P : Measure (ℕ → A)) (tail P j ⁻¹' F)) :=
          mul_le_mul_right h3 _
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  -- a limit
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, Tendsto R l (𝓝 R₀) := ⟨_, (l.map R).le_nhds_lim⟩
  have hpos : 0 < (R₀ : Measure (ProbabilityMeasure (ℕ → A))) F := by
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hR₀ hF
    have h2 : (4 * H : ℝ≥0∞)⁻¹ ≤ limsup (fun k ↦ (R k : Measure (ProbabilityMeasure (ℕ → A))) F) l :=
      le_limsup_of_frequently_le (hc.filter_mono hl).frequently
    exact (ENNReal.inv_pos.2 (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _))).trans_le
      (h2.trans h1)
  have hstep := measurePreserving_step (hmt.mono_left hl) P (R := R₀) fun f ↦ by
    simp only [← integral_meanLaw P _ (hm _)]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hR₀ f
  have hae := Measure.ae_ae_of_ae_compProd
    (ae_exists_tendsto_birkhoff hstep measurable_info (integrable_info R₀))
  obtain ⟨p, hpF, hp⟩ : ∃ p ∈ F, ∀ᵐ β ∂(stateKernel A p), ∃ l : EReal, Tendsto (fun n : ℕ ↦
      (((n : ℝ)⁻¹ * birkhoffSum step info n (p, β) : ℝ) : EReal)) atTop (𝓝 l) := by
    by_contra hcon
    exact hpos.ne' (measure_mono_null (fun p hp h ↦ hcon ⟨p, hp, h⟩) (ae_iff.1 hae))
  refine ⟨p, hpF, ?_⟩
  have hp' : ∀ᵐ β ∂(p : Measure (ℕ → A)), ∃ l : EReal, Tendsto (fun n : ℕ ↦
      (((n : ℝ)⁻¹ * birkhoffSum step info n (p, β) : ℝ) : EReal)) atTop (𝓝 l) := hp
  filter_upwards [hp', ae_cylinder_ne_zero p] with β ⟨l, hl⟩ hβ
  exact ⟨l, by simpa only [birkhoffSum_info hβ] using hl⟩

end ScalarMultifractal.One.Pair
