module

public import ScalarMultifractal.Stationary.Laws.Windows
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import ScalarMultifractal.Stationary.Laws.Words

/-! # Attainable laws and rarely missed closed sets (Section 14.2, Step 9)

Source: `sections/14b-one.tex:584-590`. Let `E` be a closed set of states. If the addresses which miss `E` on
a positive proportion of the super-blocks have exponentially small mass, then the chain of an attainable law
visits `E` almost surely, whatever its component. The relative entropy `o(n)` cannot pay for the
exponentially small mass. -/

public section

open MeasureTheory Set Filter Topology InformationTheory
open ScalarMultifractal.Stationary
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.One.Diff.Limit

/-- An event of probability at most `e^{-T}` under `ν` has probability at most `(D_KL(μ ‖ ν) + 1) / T`
under `μ`. -/
private theorem mul_measureReal_le_klDiv {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hac : μ ≪ ν) {T : ℝ} (hT : 0 ≤ T)
    {E : Set X} (hE : ν.real E ≤ Real.exp (-T)) : T * μ.real E ≤ (klDiv μ ν).toReal + 1 := by
  classical
  have hEm : MeasurableSet E := E.toFinite.measurableSet
  let u (x : X) : ℝ := (μ.rnDeriv ν x).toReal
  have hYoung (v c : ℝ) (hv : 0 ≤ v) : c * v + 1 - Real.exp c ≤ klFun v := by
    rw [klFun_apply]
    rcases hv.eq_or_lt with rfl | hv
    · simpa using (Real.exp_pos c).le
    · have h1 := Real.add_one_le_exp (c - Real.log v)
      rw [Real.exp_sub, Real.exp_log hv, le_div_iff₀ hv] at h1
      linarith
  have h1 : ∫ x, (E.indicator (fun _ ↦ T) x * u x + 1 - Real.exp (E.indicator (fun _ ↦ T) x)) ∂ν ≤
      (klDiv μ ν).toReal := by
    rw [toReal_klDiv_eq_integral_klFun hac]
    exact integral_mono .of_finite .of_finite fun x ↦ hYoung _ _ ENNReal.toReal_nonneg
  have h2 : ∫ x, (E.indicator (fun _ ↦ T) x * u x + 1 - Real.exp (E.indicator (fun _ ↦ T) x)) ∂ν =
      T * μ.real E - (Real.exp T - 1) * ν.real E := by
    have h3 (x : X) : E.indicator (fun _ ↦ T) x * u x + 1 - Real.exp (E.indicator (fun _ ↦ T) x) =
        T * E.indicator u x - (Real.exp T - 1) * E.indicator 1 x := by
      by_cases hx : x ∈ E <;> simp [hx]
      ring
    simp only [h3]
    rw [integral_sub .of_finite .of_finite, integral_const_mul, integral_const_mul, integral_indicator hEm,
      integral_indicator_one hEm, Measure.setIntegral_toReal_rnDeriv hac]
  have h4 : (Real.exp T - 1) * ν.real E ≤ 1 := by
    have h5 : 0 ≤ Real.exp T - 1 := sub_nonneg.2 (Real.one_le_exp hT)
    refine (mul_le_mul_of_nonneg_left hE h5).trans ?_
    rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [Real.exp_pos (-T)]
  linarith

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] {G : Type*}

open Classical in
/-- The number of the super-blocks `t < T` such that all the states at the times `r + j H + B`,
`j ∈ [t M, (t+1) M)`, miss `E`. -/
@[expose] noncomputable def missCount (θ : A → G → G) (x : State A G) (E : Set (State A G)) (H B M r T : ℕ)
    (α : ℕ → A) : ℕ :=
  {t ∈ Finset.range T | ∀ j ∈ Finset.Ico (t * M) ((t + 1) * M), states θ x α (r + j * H + B) ∉ E}.card

/-- The windows of `M H` states which miss `E` at the times `j H + B`. -/
private def missWindow (E : Set (State A G)) (H B M : ℕ) : Set (Fin (M * H) → State A G × A) :=
  {w | ∀ i : Fin (M * H), (∃ j < M, (i : ℕ) = j * H + B) → (w i).1 ∉ E}

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
private theorem missCount_dependsOn (θ : A → G → G) (x : State A G) (E : Set (State A G)) {H B M r T : ℕ}
    (hB : B < H) : DependsOn (missCount θ x E H B M r T) (Iio (r + T * (M * H))) := fun α β h ↦ by
  classical
  unfold missCount
  congr 1
  refine Finset.filter_congr fun t ht ↦ forall₂_congr fun j hj ↦ ?_
  have h1 : j + 1 ≤ T * M := (Nat.succ_le_of_lt (Finset.mem_Ico.1 hj).2).trans
    (Nat.mul_le_mul_right M (Finset.mem_range.1 ht))
  have h2 := Nat.mul_le_mul_right H h1
  rw [add_mul, one_mul, mul_assoc] at h2
  have h3 : states θ x α (r + j * H + B) = states θ x β (r + j * H + B) :=
    states_dependsOn θ x _ fun i hi ↦ h i (mem_Iio.2 ((mem_Iio.1 hi).trans_le (by lia)))
  rw [h3]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
/-- The number of the windows starting at `r + t M H`, `t < T`, which miss `E`. -/
private theorem sum_indicator_missWindow (θ : A → G → G) (x : State A G) (E : Set (State A G)) {H B : ℕ}
    (hB : B < H) (M r T : ℕ) (α : ℕ → A) :
    ∑ t ∈ Finset.range T, (missWindow E H B M).indicator (fun _ ↦ (1 : ℝ))
        (fun l ↦ (states θ x α (r + t * (M * H) + l), α (r + t * (M * H) + l))) = missCount θ x E H B M r T α := by
  classical
  rw [missCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine if_congr ⟨fun h j hj ↦ ?_, fun h i ⟨j, hj, hi⟩ ↦ ?_⟩ rfl rfl
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
    have he : e < M := by rw [add_mul, one_mul] at h2; lia
    have h3 : e * H + B < M * H := by
      have := Nat.mul_le_mul_right H (Nat.succ_le_of_lt he)
      rw [Nat.succ_mul] at this
      lia
    have h4 := h ⟨e * H + B, h3⟩ ⟨e, he, rfl⟩
    rwa [show r + (t * M + e) * H + B = r + t * (M * H) + (e * H + B) by ring]
  · have h4 := h (t * M + j) (Finset.mem_Ico.2 ⟨by lia, by rw [add_mul, one_mul]; lia⟩)
    simp only [hi]
    rwa [show r + t * (M * H) + (j * H + B) = r + (t * M + j) * H + B by ring]

/-- The mean number of missed super-blocks under a law `R` of small relative entropy with respect to `x.1`. -/
private theorem integral_missCount_le (θ : A → G → G) (x : State A G) {E : Set (State A G)} {H B M r T n : ℕ}
    (hB : B < H) (hn : r + T * (M * H) ≤ n) {a : ℝ} (ha : 0 ≤ a) {R : AddressLaw A}
    (hac : wordLaw R n ≪ wordLaw x.1 n)
    (hP : (x.1 : Measure (ℕ → A)).real {α | a * T < missCount θ x E H B M r T α} ≤ Real.exp (-T)) :
    ∫ α, (missCount θ x E H B M r T α : ℝ) ∂(R : Measure (ℕ → A)) ≤
      a * T + ((klDiv (wordLaw R n) (wordLaw x.1 n)).toReal + 1) := by
  classical
  have hdep : DependsOn (missCount θ x E H B M r T) (Iio n) := fun α β h ↦
    missCount_dependsOn θ x E hB fun i hi ↦ h i ((mem_Iio.1 hi).trans_le hn)
  let D : Set (ℕ → A) := {α | a * T < missCount θ x E H B M r T α}
  let D' : Set (Fin n → A) := {v | extendWord v ∈ D}
  have hD' : D = (fun (α : ℕ → A) (i : Fin n) ↦ α i) ⁻¹' D' := by
    ext α
    have h : missCount θ x E H B M r T (extendWord fun i : Fin n ↦ α i) = missCount θ x E H B M r T α :=
      hdep fun i hi ↦ congrFun (extendWord_restrict fun i : Fin n ↦ α i) ⟨i, hi⟩
    change _ ↔ a * T < (missCount θ x E H B M r T (extendWord fun i : Fin n ↦ α i) : ℝ)
    rw [h]
    exact Iff.rfl
  have hword (p : AddressLaw A) : (wordLaw p n).real D' = (p : Measure (ℕ → A)).real D := by
    rw [hD', wordLaw, map_measureReal_apply (measurable_word n) D'.toFinite.measurableSet]
  have hDm : MeasurableSet D := by
    rw [hD']
    exact measurable_word n D'.toFinite.measurableSet
  have h1 := mul_measureReal_le_klDiv hac (Nat.cast_nonneg T) (E := D') (by rw [hword]; exact hP)
  rw [hword] at h1
  have hT (α : ℕ → A) : (missCount θ x E H B M r T α : ℝ) ≤ a * T + T * D.indicator 1 α := by
    by_cases hα : α ∈ D
    · have h2 : missCount θ x E H B M r T α ≤ T :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range T)
      have h3 : (missCount θ x E H B M r T α : ℝ) ≤ T := Nat.cast_le.2 h2
      rw [indicator_of_mem hα, Pi.one_apply, mul_one]
      nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
    · rw [indicator_of_notMem hα, mul_zero, add_zero]
      exact not_lt.1 hα
  have hi : Integrable (fun α ↦ (T : ℝ) * D.indicator (1 : (ℕ → A) → ℝ) α) (R : Measure (ℕ → A)) :=
    ((integrable_const (1 : ℝ)).indicator hDm).const_mul _
  have hle := integral_mono (integrable_of_dependsOn R fun α β h ↦ congrArg (Nat.cast (R := ℝ)) (hdep h))
    ((integrable_const (a * T)).add hi) hT
  refine hle.trans ?_
  rw [integral_add' (integrable_const _) hi, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_indicator_one hDm]
  linarith

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

omit [Nonempty A] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem isOpen_missWindow {E : Set (State A G)} (hE : IsClosed E) (H B M : ℕ) :
    IsOpen (missWindow E H B M) := by
  have h : missWindow E H B M = ⋂ i : Fin (M * H), {w | (∃ j < M, (i : ℕ) = j * H + B) → (w i).1 ∉ E} := by
    ext w; simp [missWindow]
  rw [h]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  by_cases hi : ∃ j < M, (i : ℕ) = j * H + B
  · simp only [hi, true_imp_iff]
    exact hE.isOpen_compl.preimage (continuous_fst.comp (continuous_apply i))
  · simp [hi]

omit [Nonempty A] in
/-- The chain of a stationary law stays off `E` if its invariant label differs from the label on `E`. -/
private theorem le_windowLaw_missWindow {θ : A → G → G} (hθ : ∀ i, Continuous (θ i)) {Q : Measure (State A G)}
    [Nonempty A] [IsProbabilityMeasure Q] (hQ : (chainKernel θ hθ).Invariant Q) {E : Set (State A G)}
    (hE : IsClosed E) {ψ : State A G → ℝ} (hψm : Measurable ψ) {D₀ : ℝ}
    (hψ : ∀ᵐ y ∂Q, ∀ᵐ α ∂(y.1 : Measure (ℕ → A)), ∀ n, ψ (states θ y α n) = ψ y)
    (hEψ : ∀ᵐ y ∂Q, y ∈ E → ψ y = D₀) (H B M : ℕ) :
    Q {y | ψ y ≠ D₀} ≤ windowLaw θ Q (M * H) (missWindow E H B M) := by
  have hT := measurePreserving_pathStep hθ hQ
  have : IsProbabilityMeasure (pathLaw Q) := by unfold pathLaw; infer_instance
  have : SecondCountableTopology A := inferInstance
  have : OpensMeasurableSpace (State A G) := inferInstance
  have : OpensMeasurableSpace (State A G × A) := inferInstance
  have hfst : (pathLaw Q).map Prod.fst = Q := Measure.fst_compProd Q _
  have hEm : MeasurableSet {y : State A G | y ∈ E → ψ y = D₀} := by
    have h : {y : State A G | y ∈ E → ψ y = D₀} = Eᶜ ∪ ψ ⁻¹' {D₀} := by ext y; simp [imp_iff_not_or]
    rw [h]
    exact hE.measurableSet.compl.union (hψm (measurableSet_singleton _))
  have h0 : ∀ᵐ y ∂pathLaw Q, y.1 ∈ E → ψ y.1 = D₀ := by
    rw [← hfst] at hEψ
    exact (ae_map_iff measurable_fst.aemeasurable hEm).1 hEψ
  have h1 : ∀ᵐ y ∂pathLaw Q, ∀ n, states θ y.1 y.2 n ∈ E → ψ (states θ y.1 y.2 n) = D₀ := by
    refine ae_all_iff.2 fun n ↦ ((hT.iterate n).quasiMeasurePreserving.ae h0).mono fun y hy ↦ ?_
    rwa [iterate_pathStep] at hy
  have h2 : ∀ᵐ y ∂pathLaw Q, ∀ n, ψ (states θ y.1 y.2 n) = ψ y.1 := by
    refine ae_all_iff.2 fun n ↦ ?_
    have hm : Measurable fun y : State A G × (ℕ → A) ↦ states θ y.1 y.2 n := by
      have h : (fun y : State A G × (ℕ → A) ↦ states θ y.1 y.2 n) = fun y ↦ ((pathStep θ)^[n] y).1 :=
        funext fun y ↦ (congrArg Prod.fst (iterate_pathStep θ y.1 y.2 n)).symm
      rw [h]
      exact measurable_fst.comp ((measurable_pathStep hθ).iterate n)
    refine (Measure.ae_compProd_iff (measurableSet_eq_fun (hψm.comp hm) (hψm.comp measurable_fst))).2 ?_
    filter_upwards [hψ] with y hy
    rw [addressKernel_apply]
    exact hy.mono fun α h ↦ h n
  have hW := (isOpen_missWindow hE H B M).measurableSet
  rw [windowLaw, Measure.map_apply (measurable_window hθ _) hW]
  calc Q {y | ψ y ≠ D₀} = pathLaw Q {y | ψ y.1 ≠ D₀} := by
        conv_lhs => rw [← hfst]
        exact Measure.map_apply measurable_fst (hψm (measurableSet_singleton D₀).compl)
    _ ≤ _ := measure_mono_ae <| by
        filter_upwards [h1, h2] with y h1 h2 (hy : ψ y.1 ≠ D₀) i _ h3
        exact hy ((h2 _).symm.trans (h1 _ h3))

/-- A bounded continuous function below the indicator of an open set with nearly the same mean. -/
private theorem exists_le_indicator {X : Type*} [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {W : Set X} (hW : IsOpen W) {a : ℝ}
    (ha : ENNReal.ofReal a < μ W) (ha0 : 0 ≤ a) :
    ∃ F : X →ᵇ ℝ, (∀ x, F x ≤ W.indicator (fun _ ↦ 1) x) ∧ (∀ x, F x ≤ 1) ∧ a < ∫ x, F x ∂μ := by
  have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hW.isClosed_compl μ
  have h2 : μ Wᶜ < ENNReal.ofReal (1 - a) := by
    have h3 : a < μ.real W := (ENNReal.ofReal_lt_iff_lt_toReal ha0 (measure_ne_top _ _)).1 ha
    rw [← ofReal_measureReal, probReal_compl_eq_one_sub hW.measurableSet]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [measureReal_le_one (μ := μ) (s := W)])).2 (by linarith)
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const h2).exists
  let f := hW.isClosed_compl.apprSeq n
  have hf1 (x : X) : (f x : ℝ) ≤ 1 := HasOuterApproxClosed.apprSeq_apply_le_one _ n x
  have hf0 (x : X) : (0 : ℝ) ≤ f x := NNReal.coe_nonneg _
  let F : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ 1 - (f x : ℝ)) (by fun_prop) 1
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hf1 x])]
      linarith [hf0 x]
  refine ⟨F, fun x ↦ ?_, fun x ↦ sub_le_self _ (hf0 x), ?_⟩
  · by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
      exact sub_le_self _ (hf0 x)
    · rw [indicator_of_notMem hx]
      have : f x = 1 := HasOuterApproxClosed.apprSeq_apply_eq_one _ n hx
      change 1 - (f x : ℝ) ≤ 0
      rw [this]; simp
  · have hfm : Measurable fun x ↦ (f x : ℝ) := by fun_prop
    have hfi : Integrable (fun x ↦ (f x : ℝ)) μ := .of_bound hfm.aestronglyMeasurable 1
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hf0 x)]; exact hf1 x)
    change a < ∫ x, (1 - (f x : ℝ)) ∂μ
    rw [integral_sub (integrable_const _) hfi, integral_const, probReal_univ, one_smul]
    have h3 : ENNReal.ofReal (∫ x, (f x : ℝ) ∂μ) < ENNReal.ofReal (1 - a) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfi (.of_forall fun x ↦ (hf0 x))]
      simpa using hn
    have h4 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg hf0)).1 h3
    linarith only [h4]

/-- The windows starting at `j < n`, sorted by the residue of `j` modulo `N`. -/
private theorem sum_window_le {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {g : ℕ → ℝ} (hg : ∀ j, g j ≤ 1) :
    ∑ j ∈ Finset.range n, g j ≤
      ∑ r ∈ Finset.range N, ∑ t ∈ Finset.range (n / N - 1), g (r + t * N) + 2 * N := by
  have h1 : 1 ≤ n / N := (Nat.one_le_div_iff hN).2 hn
  have h2 := Nat.div_add_mod n N
  have h3 := Nat.mod_lt n hN
  obtain ⟨T, hT⟩ : ∃ T, n / N = T + 1 := ⟨n / N - 1, by lia⟩
  rw [hT, Nat.add_sub_cancel]
  rw [hT, mul_add, mul_one, mul_comm] at h2
  obtain ⟨e, rfl⟩ : ∃ e, n = T * N + e := ⟨n - T * N, by lia⟩
  have h4 : ∑ r ∈ Finset.range N, ∑ t ∈ Finset.range T, g (r + t * N) = ∑ j ∈ Finset.range (T * N), g j := by
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun j ↦ g j),
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg g ?_
    rw [finProdFinEquiv_apply_val, mul_comm]
  rw [h4, Finset.sum_range_add]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦ hg _).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast (show e ≤ 2 * N by lia)

/-- **No attainable law charges another label.** Let `ψ` be constant along the chain of the attainable law
`Q` and let `ψ = D₀` on the closed set `E`. If for every `k` there are `M` and `T₀` such that the addresses
which miss `E` on more than `T / (k + 1)` of `T` super-blocks have mass at most `e^{-T}` for all shifts and all
`T ≥ T₀`, then `ψ = D₀` almost everywhere. -/
theorem ae_eq_of_missCount [TopologicalSpace.PseudoMetrizableSpace G] {θ : A → G → G}
    (hθ : ∀ i, Continuous (θ i)) {x : State A G} {Q : ProbabilityMeasure (State A G)} (hQ : IsAttainable θ x Q)
    {E : Set (State A G)} (hE : IsClosed E) {ψ : State A G → ℝ} (hψm : Measurable ψ) {D₀ : ℝ}
    (hψ : ∀ᵐ y ∂(Q : Measure (State A G)), ∀ᵐ α ∂(y.1 : Measure (ℕ → A)), ∀ n, ψ (states θ y α n) = ψ y)
    (hEψ : ∀ᵐ y ∂(Q : Measure (State A G)), y ∈ E → ψ y = D₀) {H B : ℕ} (hB : B < H)
    (h : ∀ k : ℕ, ∃ M T₀ : ℕ, 0 < M ∧ ∀ r < M * H, ∀ T ≥ T₀, (x.1 : Measure (ℕ → A)).real
      {α | (k + 1 : ℝ)⁻¹ * T < missCount θ x E H B M r T α} ≤ Real.exp (-T)) :
    ∀ᵐ y ∂(Q : Measure (State A G)), ψ y = D₀ := by
  by_contra hne
  have hpos : (Q : Measure (State A G)) {y | ψ y ≠ D₀} ≠ 0 := fun h0 ↦ hne (ae_iff.2 h0)
  -- the constants
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ENNReal.ofReal (k + 1 : ℝ)⁻¹ < (Q : Measure (State A G)) {y | ψ y ≠ D₀} := by
    have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (k + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    exact (h1.eventually_lt_const (pos_iff_ne_zero.2 hpos)).exists
  obtain ⟨M, T₀, hM, h⟩ := h k
  set a : ℝ := (k + 1 : ℝ)⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  set N := M * H with hNdef
  have hN : 0 < N := Nat.mul_pos hM (by lia)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hinv := hQ.invariant hθ
  have : SecondCountableTopology A := inferInstance
  have : OpensMeasurableSpace (State A G) := inferInstance
  have : OpensMeasurableSpace (State A G × A) := inferInstance
  have hprob : IsProbabilityMeasure (windowLaw θ (Q : Measure (State A G)) N) := isProbabilityMeasure_windowLaw hθ _ _
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_le_indicator (windowLaw θ (Q : Measure (State A G)) N)
    (isOpen_missWindow hE H B M) (hk.trans_le (le_windowLaw_missWindow hθ hinv hE hψm hψ hEψ H B M)) ha0
  obtain ⟨R, φ, hφ, hac, hKL, hlim⟩ := hQ
  have hφt := hφ.tendsto_atTop
  have h1 := tendsto_mean_window hθ hφt hKL hlim N F
  rw [← integral_windowLaw hθ] at h1
  have hKL' : Tendsto (fun m ↦ (φ m : ℝ)⁻¹ * (klDiv (wordLaw (R (φ m)) (φ m)) (wordLaw x.1 (φ m))).toReal)
      atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hKL).congr fun m ↦ ?_
    rw [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, div_eq_inv_mul]
  have hinvφ : Tendsto (fun m ↦ (φ m : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat.comp hφt
  have h2 : Tendsto (fun m ↦ a + N * ((φ m : ℝ)⁻¹ * (klDiv (wordLaw (R (φ m)) (φ m)) (wordLaw x.1 (φ m))).toReal) +
      3 * N * (φ m : ℝ)⁻¹) atTop (𝓝 a) := by
    simpa using ((hKL'.const_mul (N : ℝ)).const_add a).add (hinvφ.const_mul (3 * N : ℝ))
  refine hF3.not_ge (le_of_tendsto_of_tendsto h1 h2 ?_)
  filter_upwards [hφt.eventually_ge_atTop ((T₀ + 1) * N), hφt.eventually_ge_atTop N] with m hm hmN
  set n := φ m
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (hN.trans_le hmN)
  set T := n / N - 1 with hTdef
  have hT₀ : T₀ ≤ T := Nat.le_sub_one_of_lt ((Nat.le_div_iff_mul_le hN).2 hm)
  have hTN : T * N + N ≤ n := by
    have h1 : 1 ≤ n / N := (Nat.one_le_div_iff hN).2 hmN
    calc T * N + N = (n / N) * N := by rw [hTdef, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left N h1)]
      _ ≤ n := Nat.div_mul_le_self n N
  let g (j : ℕ) : ℝ := ∫ α, F (fun l ↦ (states θ x α (j + l), α (j + l))) ∂(R n : Measure (ℕ → A))
  have hdep (j : ℕ) : DependsOn (fun α : ℕ → A ↦ F fun l : Fin N ↦ (states θ x α (j + l), α (j + l)))
      (Iio (j + N)) := fun α β hα ↦ congrArg F (funext fun l ↦ Prod.ext
    (states_dependsOn θ x _ fun i hi ↦ hα i ((mem_Iio.1 hi).trans (Nat.add_lt_add_left l.2 j)))
    (hα _ (Nat.add_lt_add_left l.2 j)))
  have hg (j : ℕ) : g j ≤ 1 := by
    refine (integral_mono (integrable_of_dependsOn _ (hdep j)) (integrable_const 1) fun α ↦ hF2 _).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have h3 (r : ℕ) (hr : r < N) : ∑ t ∈ Finset.range T, g (r + t * N) ≤
      a * T + ((klDiv (wordLaw (R n) n) (wordLaw x.1 n)).toReal + 1) := by
    refine le_trans ?_ (integral_missCount_le θ x hB (show r + T * (M * H) ≤ n by lia) ha0 (hac n) (h r hr T hT₀))
    rw [← integral_finsetSum _ fun t _ ↦ integrable_of_dependsOn _ (hdep _)]
    refine integral_mono (integrable_finsetSum _ fun t _ ↦ integrable_of_dependsOn _ (hdep _))
      (integrable_of_dependsOn _ fun α β h ↦ congrArg (Nat.cast (R := ℝ)) (missCount_dependsOn θ x E hB h)) fun α ↦ ?_
    simp only
    rw [← sum_indicator_missWindow θ x E hB M r T α]
    exact Finset.sum_le_sum fun t _ ↦ hF1 _
  have h4 := (sum_window_le hN hmN hg).trans (add_le_add_left (Finset.sum_le_card_nsmul _ _ _ fun r hr ↦
    h3 r (Finset.mem_range.1 hr)) _)
  rw [Finset.card_range, nsmul_eq_mul] at h4
  have h5 : (T : ℝ) * N ≤ n := by exact_mod_cast (Nat.le_add_right _ N).trans hTN
  have h6 : ∑ j ∈ Finset.range n, g j ≤
      n * a + N * (klDiv (wordLaw (R n) n) (wordLaw x.1 n)).toReal + 3 * N := by
    nlinarith [mul_le_mul_of_nonneg_left h5 ha0]
  refine (mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hn.le)).trans_eq ?_
  field_simp

end ScalarMultifractal.One.Diff.Limit
