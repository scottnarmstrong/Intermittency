module

public import MatrixChaos.Composition.Moments.Steps
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Composition.Moments.Recursion

/-! # Moments of the positions of Euler compositions

For every flow driver and every list of times increasing in `[s, t] ⊆ [s₀, Λ]`:
`E|φ^π(x) - x|^q ≤ C (t - s)^{q/2}` and `E|φ^π(x) - φ^π(y)|^q ≤ C |x - y|^q`, with `C` independent
of the multipliers (bounded by `B`), the list and the points (`sections/07-pf-composition.tex:3`,
the moment estimates behind Kunita's theorem). Every sub-list is again such a list, so the bounds
hold for all partial compositions.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- A multiplier bounded by `B` costs a factor `B` in norm. -/
theorem flowMoment_enorm_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b B : ℝ}
    (hb : |b| ≤ B) (a : E) : ‖b • a‖ₑ ≤ ENNReal.ofReal B * ‖a‖ₑ := by
  rw [enorm_smul, Real.enorm_eq_ofReal_abs]
  gcongr

/-- Position moments along a sequence of times. -/
private theorem flowMoment_position_steps [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ s t : ℝ≥0, s₀ ≤ s → t ≤ Λ → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ t) → ∀ x : EuclideanSpace ℝ (Fin d),
      MemLp (fun ω => flowEuler V b ((List.range (N + 1)).map τ) ω x - x) q P ∧
      ∫ ω, ‖flowEuler V b ((List.range (N + 1)).map τ) ω x - x‖ ^ q ∂P ≤
        C * ((t - s : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) := by
  obtain ⟨c, hc, hjet⟩ := h.exists_lintegral_jet_le q
  set B' := max B 1 with hB'
  have hB'1 : (1 : ℝ) ≤ B' := le_max_right _ _
  obtain ⟨C, hC, hrec⟩ := flowMoment_recursion_le (F := EuclideanSpace ℝ (Fin d))
    (G := EuclideanSpace ℝ (Fin d)) P d hq (K := (2 * B') ^ q * c) (by positivity) (Λ : ℝ)
  refine ⟨C, hC, fun b hb s t hs ht N τ hτ x => ?_⟩
  have hτ' : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ := fun k hk =>
    ⟨hs.trans (hτ k hk).1, (hτ k hk).2.1, (hτ k hk).2.2.trans ht⟩
  obtain ⟨𝒢, h𝒢⟩ := h.exists_filtration_steps hτ'
  set X : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω => flowEuler V b ((List.range (k + 1)).map τ) ω x with hXdef
  set δ : ℕ → ℝ := fun k => ((τ (k + 1) - τ k : ℝ≥0) : ℝ) with hδdef
  have hsum : ∑ k ∈ range N, δ k ≤ ((t - s : ℝ≥0) : ℝ) := flowEuler_sum_steps_le hτ
  have hX : ∀ k < N, Measurable[𝓕 (τ k)] (X k) := fun k hk =>
    h.measurable_flowEuler_steps hτ' x k hk.le
  have hf := fun k => flowDriver_stronglyMeasurable_increment_iSup (V := V) (τ k) (τ (k + 1))
  have hfield := fun k (hk : k < N) => h.measurable_indep_field (hτ' k hk).1 (hτ' k hk).2.1
    (hτ' k hk).2.2 (A := fun ω y => V (τ (k + 1)) ω y - V (τ k) ω y)
    (fun y => (hf k y).measurable)
  have hcont : ∀ k ω, Continuous fun y => V (τ (k + 1)) ω y - V (τ k) ω y := fun k ω =>
    (h.contDiff_increment _ _ ω).continuous
  have key := hrec 𝒢 δ N X (fun k ω y => V (τ (k + 1)) ω y - V (τ k) ω y) (fun y => y - x)
    (fun k _ => b (τ k) (τ (k + 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    (fun k ω => X k ω - x) (fun _ _ => 1) 1
    (fun k _ => NNReal.coe_nonneg _)
    (hsum.trans (NNReal.coe_le_coe.2 (tsub_le_self.trans ht)))
    (continuous_id.sub continuous_const) (fun _ _ => continuous_const)
    (fun k hk => by rw [h𝒢 k hk]; exact hX k hk)
    (fun k _ => hcont k) (fun k hk => (hfield k hk).1)
    (fun k hk => by rw [h𝒢 k hk]; exact (hfield k hk).2)
    (fun k hk y => (h.integral_jets_eq_zero (hτ' k hk).1 (hτ' k hk).2.1 (hτ' k hk).2.2 y).1)
    (fun _ _ _ => rfl)
    (fun k _ ω => by
      simp only [hXdef, flowEuler_map_range_succ, Function.comp_apply, flowStep, smul_apply,
        ContinuousLinearMap.id_apply]
      abel)
    (by
      have e : (fun ω => X 0 ω - x) = fun _ => 0 := funext fun _ => sub_self x
      rw [e]
      exact MemLp.zero)
    (fun _ _ => measurable_const) (fun _ _ _ => zero_le_one) (fun _ _ => integrable_const _)
    (fun _ _ => by simp)
    (fun k hk m hm H hH => by
      rw [h𝒢 k hk] at hH
      have hmq : m ≤ q := by omega
      have hm0 : m ≠ 0 := by omega
      obtain ⟨hu, huu', hu'⟩ := hτ' k hk
      have hJ := h.enorm_field_bound hu huu' hu'
        (A := fun ω y => V (τ (k + 1)) ω y - V (τ k) ω y)
        (fun y => (hf k y).measurable) (hcont k) (m := m)
        (w := fun _ => ENNReal.ofReal (c * δ k ^ ((m : ℝ) / 2)) * 1)
        (fun y => by rw [mul_one]; exact (hjet m hm _ _ hu huu' hu' y y).1) (hX k hk)
      refine flowMoment_lintegral_le (h.le (τ k)) hmq hB'1 hc (δ := δ k ^ ((m : ℝ) / 2))
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        (J₁ := fun ω => ‖V (τ (k + 1)) ω (X k ω) - V (τ k) ω (X k ω)‖ₑ) (J₂ := 0)
        (z₁ := 1) (z₂ := 0) (W₁ := 1) (W₂ := 0) (fun ω => ?_) hJ.1 measurable_const
        measurable_const measurable_const measurable_const measurable_const hH
        hJ.2 (fun H' _ => by simp [hm0]) (fun ω => by simp)
      · simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.one_apply, mul_one,
          Pi.zero_apply, mul_zero, add_zero]
        exact flowMoment_enorm_smul_le ((hb _ _ hu huu' hu').trans (le_max_left _ _)) _)
  refine ⟨key.1, key.2.trans ?_⟩
  have e : ∫ ω, ‖X 0 ω - x‖ ^ q ∂P = 0 := by
    have : ∀ ω, X 0 ω = x := fun _ => rfl
    simp [this, show q ≠ 0 by omega]
  rw [e, zero_add, mul_one]
  gcongr

/-- Two-point position moments along a sequence of times. -/
theorem flowMoment_twoPoint_steps [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) → ∀ x y : EuclideanSpace ℝ (Fin d),
      MemLp (fun ω => flowEuler V b ((List.range (N + 1)).map τ) ω x -
        flowEuler V b ((List.range (N + 1)).map τ) ω y) q P ∧
      ∫ ω, ‖flowEuler V b ((List.range (N + 1)).map τ) ω x -
        flowEuler V b ((List.range (N + 1)).map τ) ω y‖ ^ q ∂P ≤ C * ‖x - y‖ ^ q := by
  obtain ⟨c, hc, hjet⟩ := h.exists_lintegral_jet_le q
  set B' := max B 1 with hB'
  have hB'1 : (1 : ℝ) ≤ B' := le_max_right _ _
  obtain ⟨C, hC, hrec⟩ := flowMoment_recursion_le
    (F := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (G := EuclideanSpace ℝ (Fin d)) P d hq (K := (2 * B') ^ q * c) (by positivity) (Λ : ℝ)
  refine ⟨C, hC, fun b hb N τ hτ x y => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := h.exists_filtration_steps hτ
  set X : EuclideanSpace ℝ (Fin d) → ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun z k ω => flowEuler V b ((List.range (k + 1)).map τ) ω z with hXdef
  set δ : ℕ → ℝ := fun k => ((τ (k + 1) - τ k : ℝ≥0) : ℝ) with hδdef
  have hsum : ∑ k ∈ range N, δ k ≤ (Λ : ℝ) :=
    (flowEuler_sum_steps_le (s := s₀) (t := Λ) hτ).trans (NNReal.coe_le_coe.2 tsub_le_self)
  have hX : ∀ z, ∀ k < N, Measurable[𝓕 (τ k)] (X z k) := fun z k hk =>
    h.measurable_flowEuler_steps hτ z k hk.le
  have hf := fun k => flowDriver_stronglyMeasurable_increment_iSup (V := V) (τ k) (τ (k + 1))
  have hfield := fun k (hk : k < N) => h.measurable_indep_field (hτ k hk).1 (hτ k hk).2.1
    (hτ k hk).2.2 (A := fun ω (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      (V (τ (k + 1)) ω p.1 - V (τ k) ω p.1) - (V (τ (k + 1)) ω p.2 - V (τ k) ω p.2))
    (fun p => ((hf k p.1).sub (hf k p.2)).measurable)
  have hcont : ∀ k ω, Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (V (τ (k + 1)) ω p.1 - V (τ k) ω p.1) - (V (τ (k + 1)) ω p.2 - V (τ k) ω p.2) :=
    fun k ω => ((h.contDiff_increment _ _ ω).continuous.comp continuous_fst).sub
      ((h.contDiff_increment _ _ ω).continuous.comp continuous_snd)
  have key := hrec 𝒢 δ N (fun k ω => (X x k ω, X y k ω))
    (fun k ω p => (V (τ (k + 1)) ω p.1 - V (τ k) ω p.1) - (V (τ (k + 1)) ω p.2 - V (τ k) ω p.2))
    (fun p => p.1 - p.2)
    (fun k _ => b (τ k) (τ (k + 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    (fun k ω => X x k ω - X y k ω) (fun _ _ => 0) 0
    (fun k _ => NNReal.coe_nonneg _) hsum
    (continuous_fst.sub continuous_snd) (fun _ _ => continuous_const)
    (fun k hk => by rw [h𝒢 k hk]; exact (hX x k hk).prodMk (hX y k hk))
    (fun k _ => hcont k) (fun k hk => (hfield k hk).1)
    (fun k hk => by rw [h𝒢 k hk]; exact (hfield k hk).2)
    (fun k hk p => by
      obtain ⟨hu, huu', hu'⟩ := hτ k hk
      have h1 := (h.integral_jets_eq_zero hu huu' hu' p.1).1
      have h2 := (h.integral_jets_eq_zero hu huu' hu' p.2).1
      exact ⟨h1.1.sub h2.1, by rw [integral_sub h1.1 h2.1, h1.2, h2.2, sub_zero]⟩)
    (fun _ _ _ => rfl)
    (fun k _ ω => by
      simp only [hXdef, flowEuler_map_range_succ, Function.comp_apply, flowStep, smul_apply,
        ContinuousLinearMap.id_apply]
      module)
    (by
      have e : (fun ω => X x 0 ω - X y 0 ω) = fun _ => x - y := rfl
      rw [e]
      exact memLp_const _)
    (fun _ _ => measurable_const) (fun _ _ _ => le_rfl) (fun _ _ => integrable_const _)
    (fun _ _ => by simp [show q ≠ 0 by omega])
    (fun k hk m hm H hH => by
      rw [h𝒢 k hk] at hH
      have hmq : m ≤ q := by omega
      have hm0 : m ≠ 0 := by omega
      obtain ⟨hu, huu', hu'⟩ := hτ k hk
      have hW : Measurable[𝓕 (τ k)] fun ω => ‖X x k ω - X y k ω‖ₑ ^ m :=
        ((ENNReal.continuous_pow m).comp (continuous_enorm.comp
          (continuous_fst.sub continuous_snd))).measurable.comp
          ((hX x k hk).prodMk (hX y k hk))
      have hJ := h.enorm_field_bound hu huu' hu'
        (A := fun ω (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
          (V (τ (k + 1)) ω p.1 - V (τ k) ω p.1) - (V (τ (k + 1)) ω p.2 - V (τ k) ω p.2))
        (fun p => ((hf k p.1).sub (hf k p.2)).measurable) (hcont k) (m := m)
        (w := fun p => ENNReal.ofReal (c * δ k ^ ((m : ℝ) / 2)) * ‖p.1 - p.2‖ₑ ^ m)
        (fun p => (hjet m hm _ _ hu huu' hu' p.1 p.2).2.2.2.1.trans_eq (by
          rw [ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg (NNReal.coe_nonneg _) _)),
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]))
        ((hX x k hk).prodMk (hX y k hk))
      refine flowMoment_lintegral_le (h.le (τ k)) hmq hB'1 hc (δ := δ k ^ ((m : ℝ) / 2))
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        (J₁ := fun ω => ‖(V (τ (k + 1)) ω (X x k ω) - V (τ k) ω (X x k ω)) -
          (V (τ (k + 1)) ω (X y k ω) - V (τ k) ω (X y k ω))‖ₑ) (J₂ := 0)
        (z₁ := 1) (z₂ := 0) (W₁ := fun ω => ‖X x k ω - X y k ω‖ₑ ^ m) (W₂ := 0)
        (fun ω => ?_) hJ.1 measurable_const
        measurable_const measurable_const hW measurable_const hH
        hJ.2 (fun H' _ => by simp [hm0]) (fun ω => by simp [hm0])
      · simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.one_apply, mul_one,
          Pi.zero_apply, mul_zero, add_zero]
        exact flowMoment_enorm_smul_le ((hb _ _ hu huu' hu').trans (le_max_left _ _)) _)
  refine ⟨key.1, key.2.trans_eq ?_⟩
  have e : ∀ ω, X x 0 ω - X y 0 ω = x - y := fun _ => rfl
  simp [e]

/-- `E |φ^π(x) - x|^q ≤ C (t - s)^{q/2}` for the lists `π` increasing in `[s, t]`. -/
theorem IsFlowDriver.exists_moment_flowEuler_sub_self_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, ∀ b : ℝ≥0 → ℝ≥0 → ℝ, (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → ∀ s t : ℝ≥0, s₀ ≤ s → t ≤ Λ →
      (∀ u ∈ π, u ∈ Set.Icc s t) → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖flowEuler V b π ω x - x‖ ^ q) P ∧
      ∫ ω, ‖flowEuler V b π ω x - x‖ ^ q ∂P ≤ C * ((t - s : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) := by
  obtain ⟨C, _, hC⟩ := flowMoment_position_steps h B hq
  refine ⟨C, fun b hb π hπ s t hs ht hmem x => ?_⟩
  obtain ⟨N, τ, hτ, e⟩ := flowEuler_exists_steps (Ω := Ω) (d := d) hπ hmem
  have key := hC b hb s t hs ht N τ hτ x
  simp only [e]
  exact ⟨key.1.integrable_norm_pow (by omega), key.2⟩

/-- `E |φ^π(x) - φ^π(y)|^q ≤ C |x - y|^q` for the lists `π` increasing in `[s₀, Λ]`. -/
theorem IsFlowDriver.exists_moment_flowEuler_sub_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, ∀ b : ℝ≥0 → ℝ≥0 → ℝ, (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → (∀ u ∈ π, u ∈ Set.Icc s₀ Λ) →
      ∀ x y : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖flowEuler V b π ω x - flowEuler V b π ω y‖ ^ q) P ∧
      ∫ ω, ‖flowEuler V b π ω x - flowEuler V b π ω y‖ ^ q ∂P ≤ C * ‖x - y‖ ^ q := by
  obtain ⟨C, _, hC⟩ := flowMoment_twoPoint_steps h B hq
  refine ⟨C, fun b hb π hπ hmem x y => ?_⟩
  obtain ⟨N, τ, hτ, e⟩ := flowEuler_exists_steps (Ω := Ω) (d := d) hπ hmem
  have key := hC b hb N τ hτ x y
  simp only [e]
  exact ⟨key.1.integrable_norm_pow (by omega), key.2⟩

end MatrixChaos
