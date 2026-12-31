module

public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Composition.Moments.Jets
public import Mathlib.Probability.Process.Filtration
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Moments.Freeze
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Euler compositions along a finite sequence of times

The Euler composition over a list of times is rewritten along a sequence `τ 0, …, τ N`, so that its
positions and directional derivatives become recursions adapted to `k ↦ 𝓕 (τ k)`; the jets of the
`k`-th increment are independent of `𝓕 (τ k)`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}

/-- The composition along `τ 0, …, τ (k+1)` is one more step after the one along
`τ 0, …, τ k`. -/
theorem flowEuler_map_range_succ (τ : ℕ → ℝ≥0) (k : ℕ) (ω : Ω) :
    flowEuler V b ((List.range (k + 2)).map τ) ω =
      flowStep V b (τ k) (τ (k + 1)) ω ∘ flowEuler V b ((List.range (k + 1)).map τ) ω := by
  have hlast : ((List.range (k + 1)).map τ).getLast? = some (τ k) := by
    rw [List.getLast?_map, List.getLast?_range]
    rfl
  rw [List.range_succ (n := k + 1), List.map_append, List.map_singleton, flowEuler_concat hlast]

/-- The Jacobian recursion along `τ`. -/
theorem fderiv_flowEuler_map_range_succ (hV : ∀ u ω, Differentiable ℝ (V u ω)) (τ : ℕ → ℝ≥0)
    (k : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (flowEuler V b ((List.range (k + 2)).map τ) ω) x =
      (1 + b (τ k) (τ (k + 1)) • fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
        (flowEuler V b ((List.range (k + 1)).map τ) ω x)) *
        fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) x := by
  rw [flowEuler_map_range_succ]
  exact ((hasFDerivAt_flowStep hV _ _ ω _).comp x
    (differentiable_flowEuler hV _ ω x).hasFDerivAt).fderiv

/-- A list of times increasing in `[s, t]` as a finite sequence. -/
theorem flowEuler_exists_steps {π : List ℝ≥0} (hπ : π.Pairwise (· ≤ ·)) {s t : ℝ≥0}
    (hmem : ∀ u ∈ π, u ∈ Set.Icc s t) :
    ∃ (N : ℕ) (τ : ℕ → ℝ≥0), (∀ k < N, s ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ t) ∧
      ∀ (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (b : ℝ≥0 → ℝ≥0 → ℝ)
        (ω : Ω), flowEuler V b π ω = flowEuler V b ((List.range (N + 1)).map τ) ω := by
  refine ⟨π.length - 1, fun k => π.getD k 0, fun k hk => ?_, fun V b ω => ?_⟩
  · have h0 : k < π.length := by omega
    have h1 : k + 1 < π.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
      List.getElem?_eq_getElem h1, Option.getD_some]
    exact ⟨(hmem _ (List.getElem_mem h0)).1,
      List.pairwise_iff_getElem.1 hπ k (k + 1) h0 h1 (Nat.lt_succ_self k),
      (hmem _ (List.getElem_mem h1)).2⟩
  · rcases π with _ | ⟨a, π⟩
    · rfl
    have e : (List.range ((a :: π).length - 1 + 1)).map (fun k => (a :: π).getD k 0) =
        a :: π := by
      refine List.ext_getElem (by simp) fun i _ h => ?_
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h, Option.getD_some]
    rw [e]

/-- The step lengths add up to at most the length of the interval. -/
theorem flowEuler_sum_steps_le {s t : ℝ≥0} {N : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : ∀ k < N, s ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ t) :
    ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ≤ ((t - s : ℝ≥0) : ℝ) := by
  have key : ∀ n ≤ N, 0 < n → s + ∑ k ∈ range n, (τ (k + 1) - τ k) ≤ τ n := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (lt_irrefl 0)
    | succ n ih =>
      intro hn _
      rw [sum_range_succ, ← add_assoc]
      have hstep := (hτ n hn).2.1
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rw [sum_range_zero, add_zero]
        exact (add_le_add (hτ 0 hn).1 le_rfl).trans_eq (add_tsub_cancel_of_le hstep)
      · exact (add_le_add (ih (Nat.le_of_succ_le hn) hn0) le_rfl).trans_eq
          (add_tsub_cancel_of_le hstep)
  rw [← NNReal.coe_sum, NNReal.coe_le_coe]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hN
  refine le_tsub_of_add_le_left ((key _ le_rfl hN).trans ?_)
  simpa only [Nat.zero_add] using (hτ n (by omega)).2.2

/-- The filtration `k ↦ 𝓕 (τ k)` of a flow driver along a sequence of times. -/
theorem IsFlowDriver.exists_filtration_steps (h : IsFlowDriver P 𝓕 s₀ Λ V) {N : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) :
    ∃ 𝒢 : Filtration ℕ mΩ, ∀ k < N, 𝒢 k = 𝓕 (τ k) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact ⟨Filtration.const ℕ ⊥ bot_le, fun k hk => by omega⟩
  have hmono : ∀ i j, i ≤ j → j < N → τ i ≤ τ j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun hj => (ih (by omega)).trans (hτ _ (by omega)).2.1
  refine ⟨⟨fun k => 𝓕 (τ (min k (N - 1))), fun i j hij => ?_, fun k => h.le _⟩, fun k hk => ?_⟩
  · exact h.mono _ _ (hτ _ (by omega)).1 (hmono _ _ (min_le_min_right _ hij) (by omega))
  · change 𝓕 (τ (min k (N - 1))) = 𝓕 (τ k)
    rw [min_eq_left (by omega)]

/-- A continuous random field at a measurable random point is measurable, for any
`σ`-algebra. -/
theorem flowDriver_measurable_eval {Ω E G : Type*} {m : MeasurableSpace Ω} [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] [TopologicalSpace G] [TopologicalSpace.PseudoMetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G] (A : Ω → E → G) (hc : ∀ ω, Continuous (A ω))
    (hm : ∀ y, StronglyMeasurable fun ω => A ω y) {Y : Ω → E} (hY : Measurable Y) :
    Measurable fun ω => A ω (Y ω) :=
  ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun y ω => A ω y) hc
    hm).comp_measurable (hY.prodMk measurable_id)).measurable

/-- Positions are adapted. -/
theorem IsFlowDriver.measurable_flowEuler_steps (h : IsFlowDriver P 𝓕 s₀ Λ V) {N : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ k ≤ N, Measurable[𝓕 (τ k)]
      fun ω => flowEuler V b ((List.range (k + 1)).map τ) ω x := by
  intro k
  induction k with
  | zero => exact fun _ => measurable_const
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1, h2⟩ := hτ k hk
    have hX := (ih (Nat.le_of_succ_le hk)).mono (h.mono _ _ h0 h1) le_rfl
    have hΔ : ∀ y, StronglyMeasurable[𝓕 (τ (k + 1))]
        fun ω => V (τ (k + 1)) ω y - V (τ k) ω y := fun y =>
      (h.measurable_increment ⟨h0, h1⟩ ⟨h0.trans h1, le_rfl⟩ h2 y).stronglyMeasurable
    have hΔX : Measurable[𝓕 (τ (k + 1))] fun ω =>
        V (τ (k + 1)) ω (flowEuler V b ((List.range (k + 1)).map τ) ω x) -
          V (τ k) ω (flowEuler V b ((List.range (k + 1)).map τ) ω x) :=
      flowDriver_measurable_eval (fun ω y => V (τ (k + 1)) ω y - V (τ k) ω y)
        (fun ω => (h.contDiff_increment _ _ ω).continuous) hΔ hX
    simp only [flowEuler_map_range_succ, Function.comp_apply, flowStep]
    exact hX.add (hΔX.const_smul (b (τ k) (τ (k + 1))))

/-- Directional derivatives of the positions are adapted. -/
theorem IsFlowDriver.measurable_fderiv_flowEuler_steps (h : IsFlowDriver P 𝓕 s₀ Λ V) {N : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ∀ k ≤ N, Measurable[𝓕 (τ k)]
      fun ω => fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) x v := by
  have hV : ∀ u ω, Differentiable ℝ (V u ω) := fun u ω =>
    (h.smooth u ω).differentiable (by norm_num)
  intro k
  induction k with
  | zero =>
    intro _
    have e : ∀ ω, flowEuler V b ((List.range (0 + 1)).map τ) ω = id := fun ω => rfl
    simp only [e, fderiv_id]
    exact measurable_const
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1, h2⟩ := hτ k hk
    have hD := (ih (Nat.le_of_succ_le hk)).mono (h.mono _ _ h0 h1) le_rfl
    have hX := (h.measurable_flowEuler_steps (b := b) hτ x k (Nat.le_of_succ_le hk)).mono
      (h.mono _ _ h0 h1) le_rfl
    have hΔ : ∀ y, StronglyMeasurable[𝓕 (τ (k + 1))]
        fun ω => V (τ (k + 1)) ω y - V (τ k) ω y := fun y =>
      (h.measurable_increment ⟨h0, h1⟩ ⟨h0.trans h1, le_rfl⟩ h2 y).stronglyMeasurable
    have hDΔ : StronglyMeasurable[𝓕 (τ (k + 1))] fun ω =>
        fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
          (flowEuler V b ((List.range (k + 1)).map τ) ω x) :=
      measurable_fderiv_comp (m := 𝓕 (τ (k + 1)))
        (fun ω => (h.contDiff_increment _ _ ω).of_le (by norm_num)) hΔ hX
    have hprod : Measurable[𝓕 (τ (k + 1))] fun ω =>
        fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
          (flowEuler V b ((List.range (k + 1)).map τ) ω x)
          (fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) x v) :=
      (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        (hDΔ.prodMk hD.stronglyMeasurable) :).measurable
    simp only [fderiv_flowEuler_map_range_succ hV, mul_apply_eq_comp, add_apply,
      one_apply_eq_self, smul_apply]
    exact hD.add (hprod.const_smul (b (τ k) (τ (k + 1))))

/-- A random field built from the increment over `[u, u']` is measurable and independent of
`𝓕 u`. -/
theorem IsFlowDriver.measurable_indep_field (h : IsFlowDriver P 𝓕 s₀ Λ V) {u u' : ℝ≥0}
    (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) {F G : Type*} [MeasurableSpace G]
    {A : Ω → F → G}
    (hA : ∀ y, Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance] fun ω => A ω y) :
    (∀ y, Measurable fun ω => A ω y) ∧
      Indep (⨆ y, MeasurableSpace.comap (fun ω => A ω y) inferInstance) (𝓕 u) P := by
  refine ⟨fun y => (hA y).mono (iSup_le fun x => ?_) le_rfl,
    indep_of_indep_of_le_left (h.indep u u' hu huu' hu') (iSup_le fun y => (hA y).comap_le)⟩
  exact ((h.measurable u' x).sub (h.measurable u x)).comap_le

/-- The increment at each point is measurable for the `σ`-algebra of the increments. -/
theorem flowDriver_stronglyMeasurable_increment_iSup (u u' : ℝ≥0)
    (y : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable[⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance]
      fun ω => V u' ω y - V u ω y :=
  (measurable_iff_comap_le.2 (le_iSup (fun x : EuclideanSpace ℝ (Fin d) =>
    MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance) y)).stronglyMeasurable

/-- A field of the increment over `[u, u']` at an `𝓕 u`-measurable point: measurability of its norm
and its conditional moments from the moments at fixed points. -/
theorem IsFlowDriver.enorm_field_bound [IsProbabilityMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {A : Ω → F → G}
    (hA : ∀ y, Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance] fun ω => A ω y)
    (hAc : ∀ ω, Continuous (A ω)) {m : ℕ} {w : F → ℝ≥0∞}
    (hw : ∀ y, ∫⁻ ω, ‖A ω y‖ₑ ^ m ∂P ≤ w y) {Y : Ω → F} (hY : Measurable[𝓕 u] Y) :
    Measurable (fun ω => ‖A ω (Y ω)‖ₑ) ∧ ∀ H : Ω → ℝ≥0∞, Measurable[𝓕 u] H →
      ∫⁻ ω, H ω * ‖A ω (Y ω)‖ₑ ^ m ∂P ≤ ∫⁻ ω, H ω * w (Y ω) ∂P := by
  have hfield := h.measurable_indep_field hu huu' hu' hA
  exact ⟨(flowDriver_measurable_eval A hAc (fun y => (hfield.1 y).stronglyMeasurable)
      (hY.mono (h.le u) le_rfl)).enorm,
    fun H hH => randomPoint_lintegral_enorm_pow_le (h.le u) hAc hfield.1 hfield.2 hw hY hH⟩

end MatrixChaos
