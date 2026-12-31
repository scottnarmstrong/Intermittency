module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import ScalarMultifractal.Stationary.Laws.Words
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! # Empirical limits along a typical address (Section 10b.1, Step 6)

Source: `sections/10b-heights.tex:42`. The empirical law `n⁻¹ ∑_{j<n} δ_{X_j}` along `α` depends on the first
`n` digits. For almost every `α`, if it lies in a set `U` of a countable basis at a large time `n`, then
`U` has probability at least `e^{-δn}` at this time. Conditioning the words on `U` costs the relative
entropy `-log P(U) ≤ δn`, so every limit of the empirical laws is attainable. The source uses the bounded
Lipschitz distance; here the basis of the compact set of the averaged laws is enough, since the averaged
law is the mean of the empirical laws. -/

public section

open MeasureTheory Set PiNat Filter Topology InformationTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

open Classical in
/-- **Conditioning on an event of the first `n` digits** costs the relative entropy `-log P(E)`. -/
private theorem exists_conditioned (P : AddressLaw A) {n : ℕ} {E : Set (ℕ → A)} (hE : DependsOn (· ∈ E) (Iio n))
    {c : ℝ} (hc : 0 < c) (hcE : c ≤ (P : Measure (ℕ → A)).real E) :
    ∃ R : AddressLaw A, wordLaw R n ≪ wordLaw P n ∧ (∀ v, extendWord v ∉ E → wordMass R n v = 0) ∧
      0 ≤ meanInformation P R n - meanInformation R R n ∧
      meanInformation P R n - meanInformation R R n ≤ (n : ℝ)⁻¹ * -Real.logb 3 c := by
  set m := (P : Measure (ℕ → A)).real E
  have hm : 0 < m := hc.trans_le hcE
  let r (v : Fin n → A) : ℝ := if extendWord v ∈ E then wordMass P n v / m else 0
  have hr0 (v : Fin n → A) : 0 ≤ r v := by
    simp only [r]
    split_ifs
    · exact div_nonneg (wordMass_nonneg _ _ _) hm.le
    · exact le_rfl
  have hr1 : ∑ v, r v = 1 := by
    have hd : DependsOn (E.indicator fun _ ↦ (1 : ℝ)) (Iio n) := fun α β h ↦ by
      have := hE h
      simp only [indicator_apply, this]
    have h1 := integral_eq_sum_word P hd
    have hEm : MeasurableSet E := by
      have h := (continuous_of_dependsOn hd).measurable (measurableSet_singleton 1)
      convert h using 1
      ext α
      by_cases hα : α ∈ E <;> simp [hα]
    rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one] at h1
    have h2 (v : Fin n → A) : r v = (P : Measure (ℕ → A)).real (cylinder (extendWord v) n) *
        E.indicator (fun _ ↦ (1 : ℝ)) (extendWord v) / m := by
      by_cases hv : extendWord v ∈ E <;> simp [r, hv, wordMass]
    rw [Finset.sum_congr rfl fun v _ ↦ h2 v, ← Finset.sum_div, ← h1]
    exact div_self hm.ne'
  obtain ⟨R, hR⟩ := exists_wordMass_eq hr0 hr1
  have hI : meanInformation P R n - meanInformation R R n = (n : ℝ)⁻¹ * -Real.logb 3 m := by
    have h (v : Fin n → A) : wordMass R n v * -Real.logb 3 (wordMass P n v) -
        wordMass R n v * -Real.logb 3 (wordMass R n v) = wordMass R n v * -Real.logb 3 m := by
      rw [hR]
      by_cases hv : extendWord v ∈ E
      · rcases (wordMass_nonneg P n v).eq_or_lt with h0 | h0
        · simp [r, ← h0]
        · simp only [r, hv, ite_true]
          rw [Real.logb_div h0.ne' hm.ne']
          ring
      · simp [r, hv]
    rw [meanInformation_eq_sum, meanInformation_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun v _ ↦ h v, ← Finset.sum_mul, sum_wordMass, one_mul]
  have hm1 : m ≤ 1 := measureReal_le_one
  refine ⟨R, wordLaw_ac_iff.2 fun v hv ↦ by simp [hR, r, hv], fun v hv ↦ by simp [hR, r, hv], ?_, ?_⟩
  · rw [hI]
    exact mul_nonneg (by positivity) (neg_nonneg.2 (Real.logb_nonpos (by norm_num) hm.le hm1))
  · rw [hI]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hc hcE)) (by positivity)

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The empirical law `n⁻¹ ∑_{j<n} δ_{X_j}` of the states along the address `α`. -/
@[expose] noncomputable def empiricalLaw (θ : A → G → G) (x : State A G) (α : ℕ → A) (n : ℕ) :
    ProbabilityMeasure (State A G) := avgLaw θ x (diracProba α) n

variable [SecondCountableTopology G]

theorem integral_empiricalLaw (θ : A → G → G) (x : State A G) (α : ℕ → A) {n : ℕ} (hn : n ≠ 0)
    (f : State A G →ᵇ ℝ) : ∫ y, f y ∂(empiricalLaw θ x α n : Measure (State A G)) =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (states θ x α j) := by
  rw [empiricalLaw, integral_avgLaw θ x _ hn]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_dirac' _ _ (f.continuous.measurable.comp (measurable_states θ x j)).stronglyMeasurable

private theorem empiricalLaw_dependsOn [TopologicalSpace.PseudoMetrizableSpace G] (θ : A → G → G) (x : State A G)
    {n : ℕ} (hn : n ≠ 0) : DependsOn (fun α ↦ empiricalLaw θ x α n) (Iio n) := fun α β h ↦ by
  change empiricalLaw θ x α n = empiricalLaw θ x β n
  refine ProbabilityMeasure.toMeasure_injective (ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_)
  refine (integral_empiricalLaw θ x α hn f).trans (.trans ?_ (integral_empiricalLaw θ x β hn f).symm)
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ congrArg f (states_dependsOn θ x j fun i hi ↦ h i ?_)
  exact (mem_Iio.1 hi).trans (Finset.mem_range.1 hj)

/-- The averaged law is the mean of the empirical laws. -/
private theorem integral_avgLaw_eq_sum (θ : A → G → G) (x : State A G) (R : AddressLaw A) {n : ℕ} (hn : n ≠ 0)
    (f : State A G →ᵇ ℝ) : ∫ y, f y ∂(avgLaw θ x R n : Measure (State A G)) =
      ∑ v, wordMass R n v * ∫ y, f y ∂(empiricalLaw θ x (extendWord v) n : Measure (State A G)) := by
  have hd (j : ℕ) : DependsOn (fun α ↦ f (states θ x α j)) (Iio j) := fun _ _ h ↦
    congrArg f (states_dependsOn θ x j h)
  rw [integral_avgLaw θ x R hn, ← integral_finsetSum _ fun j _ ↦ integrable_of_dependsOn R (hd j),
    integral_eq_sum_word R (n := n) fun α β h ↦ Finset.sum_congr rfl fun j hj ↦ hd j fun i hi ↦
      h i ((mem_Iio.1 hi).trans (Finset.mem_range.1 hj)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_empiricalLaw θ x _ hn]
  simp only [wordMass]
  ring

/-- **Individual addresses.** If the averaged laws are relatively compact, then for almost every address every
limit `Q` of the empirical laws along a subsequence is attainable, and `∫ H₃(w) dQ` is the limit of
`-n⁻¹ log₃ P([α|n])` along the subsequence. -/
theorem ae_isAttainable_of_tendsto_empiricalLaw [TopologicalSpace.MetrizableSpace G] {θ : A → G → G} {x : State A G}
    {K : Set (ProbabilityMeasure (State A G))} (hK : IsCompact K)
    (hKn : ∀ (R : AddressLaw A) (n : ℕ), n ≠ 0 → avgLaw θ x R n ∈ K) :
    ∀ᵐ α ∂(x.1 : Measure (ℕ → A)), ∀ (φ : ℕ → ℕ) (Q : ProbabilityMeasure (State A G)), StrictMono φ →
      Tendsto (fun k ↦ empiricalLaw θ x α (φ k)) atTop (𝓝 Q) → IsAttainable θ x Q ∧
        Tendsto (fun k ↦ (φ k : ℝ)⁻¹ * -Real.logb 3 ((x.1 : Measure (ℕ → A)).real (cylinder α (φ k)))) atTop
          (𝓝 (∫ y, digitEntropy y.1 ∂(Q : Measure (State A G)))) := by
  let P : Measure (ℕ → A) := x.1
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (State A G))
  have : SecondCountableTopology K := inferInstance
  let 𝒢 := TopologicalSpace.countableBasis K
  let E (U : Set K) (n : ℕ) : Set (ℕ → A) := {α | empiricalLaw θ x α n ∈ Subtype.val '' U}
  have hBC : ∀ᵐ α ∂P, ∀ U ∈ 𝒢, ∀ l : ℕ, ∀ᶠ n : ℕ in atTop, α ∈ E U n →
      Real.exp (-(1 / ((l : ℝ) + 1))) ^ n ≤ P.real (E U n) := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis K)).2 fun U _ ↦ ae_all_iff.2 fun l ↦ ?_
    set r := Real.exp (-(1 / ((l : ℝ) + 1)))
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
    have hs : ∑' n, P {α | α ∈ E U n ∧ P.real (E U n) < r ^ n} ≠ ∞ := by
      refine ne_top_of_le_ne_top (Summable.tsum_ofReal_ne_top (summable_geometric_of_lt_one hr0.le hr1))
        (ENNReal.tsum_le_tsum fun n ↦ ?_)
      by_cases h : P.real (E U n) < r ^ n
      · refine (measure_mono fun α hα ↦ hα.1).trans ?_
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal h.le
      · simp [h]
    filter_upwards [ae_eventually_notMem hs] with α hα
    exact hα.mono fun n hn hE ↦ not_lt.1 fun h ↦ hn ⟨hE, h⟩
  filter_upwards [hBC, ae_tendsto_information x.1] with α hα hM φ Q hφ hQ
  refine ⟨?_, ?_⟩
  · have hφ0 := hφ.tendsto_atTop.eventually_ne_atTop 0
    have hQK : Q ∈ K := hK.isClosed.mem_of_tendsto hQ (hφ0.mono fun k hk ↦ hKn _ _ hk)
    obtain ⟨V, hV⟩ := (𝓝 (⟨Q, hQK⟩ : K)).exists_antitone_basis
    choose U hU hQU hUV using fun l ↦
      (TopologicalSpace.isBasis_countableBasis K).mem_nhds_iff.1 (hV.mem l)
    have key (l : ℕ) : ∀ᶠ k in atTop, φ k ≠ 0 ∧ Real.exp (-(1 / ((l : ℝ) + 1))) ^ φ k ≤ P.real (E (U l) (φ k)) := by
      have hUo : IsOpen (U l) := TopologicalSpace.isOpen_of_mem_countableBasis (hU l)
      obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hUo
      have hQW : Q ∈ W := by
        have : (⟨Q, hQK⟩ : K) ∈ Subtype.val ⁻¹' W := hWU ▸ hQU l
        exact this
      filter_upwards [hφ0, hQ.eventually (hW.mem_nhds hQW), hφ.tendsto_atTop.eventually (hα _ (hU l) l)]
        with k h1 h2 h3
      refine ⟨h1, h3 ⟨⟨_, hKn _ _ h1⟩, ?_, rfl⟩⟩
      rw [← hWU]
      exact h2
    obtain ⟨κ, hκ, h⟩ := extraction_forall_of_eventually key
    have hdep (l : ℕ) : DependsOn (· ∈ E (U l) (φ (κ l))) (Iio (φ (κ l))) := fun β β' hβ ↦
      congrArg (· ∈ Subtype.val '' U l) (empiricalLaw_dependsOn θ x (h l).1 hβ)
    choose R hac hR0 hI0 hI using fun l ↦ exists_conditioned x.1 (hdep l) (by positivity) (h l).2
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine isAttainable_of_tendsto (R := R) (φ := φ ∘ κ) (hφ.comp hκ) hac
      (tendsto_klDiv_of_sub hac (fun l ↦ (h l).1) ?_) ?_
    · have hz' := hz.div_const (Real.log 3)
      rw [zero_div] at hz'
      refine squeeze_zero hI0 (fun l ↦ (hI l).trans_eq ?_) hz'
      have : ((φ (κ l) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (h l).1
      rw [Real.logb, Real.log_pow, Real.log_exp]
      field_simp
    · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      have hf : ∀ᶠ q : K in 𝓝 ⟨Q, hQK⟩, dist (∫ y, f y ∂(q.1 : Measure (State A G)))
          (∫ y, f y ∂(Q : Measure (State A G))) < ε / 2 :=
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
          continuous_subtype_val).continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
      obtain ⟨L, -, hL⟩ := hV.toHasBasis.eventually_iff.1 hf
      filter_upwards [eventually_ge_atTop L] with l hl
      refine lt_of_le_of_lt ?_ (half_lt_self hε)
      set c := ∫ y, f y ∂(Q : Measure (State A G))
      have hsum : ∫ y, f y ∂(avgLaw θ x (R l) (φ (κ l)) : Measure (State A G)) - c =
          ∑ v, wordMass (R l) (φ (κ l)) v *
            (∫ y, f y ∂(empiricalLaw θ x (extendWord v) (φ (κ l)) : Measure (State A G)) - c) := by
        rw [integral_avgLaw_eq_sum θ x (R l) (h l).1]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_wordMass, one_mul]
      rw [Real.dist_eq, Function.comp_apply, hsum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun v ↦ wordMass (R l) (φ (κ l)) v * (ε / 2)) fun v _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, sum_wordMass, one_mul]))
      rw [abs_mul, abs_of_nonneg (wordMass_nonneg _ _ _)]
      by_cases hv : extendWord v ∈ E (U l) (φ (κ l))
      · obtain ⟨q, hq, hqe⟩ := hv
        have := hL (hV.antitone hl (hUV l hq))
        rw [hqe] at this
        exact mul_le_mul_of_nonneg_left this.le (wordMass_nonneg _ _ _)
      · rw [hR0 l v hv, zero_mul, zero_mul]
  · let H : State A G →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_digitEntropy⟩).compContinuous
      ⟨Prod.fst, continuous_fst⟩
    have h1 := (hM.comp hφ.tendsto_atTop).add (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ H)
    rw [zero_add] at h1
    refine h1.congr' ((hφ.tendsto_atTop.eventually_ne_atTop 0).mono fun k hk ↦ ?_)
    rw [integral_empiricalLaw θ x α hk, Function.comp_apply]
    have h2 (j : ℕ) : H (states θ x α j) = digitEntropy (condLaw x.1 α j) := by
      rw [← states_fst θ]
      rfl
    simp only [h2]
    ring

end ScalarMultifractal.Stationary
