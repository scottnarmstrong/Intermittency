module

public import MatrixChaos.Composition.Moments.Position
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Composition.Moments.Recursion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Moments of the Jacobians of Euler compositions

For every flow driver and every list of times increasing in `[s, t] ⊆ [s₀, Λ]`:
`E‖Dφ^π(x) - 1‖^q ≤ C (t - s)^{q/2}`, `E‖Dφ^π(x)‖^q ≤ C` and
`E‖Dφ^π(x) - Dφ^π(y)‖^q ≤ C |x - y|^q`, in operator norm (`sections/07-pf-composition.tex:3`). The
recursions are run on the directional derivatives `Dφ^π(x) v`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- A norm dominated by a finite sum of norms of `L^q` variables. -/
theorem flowMoment_norm_pow_le_sum {E F ι : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [Fintype ι] {q : ℕ} (hq : q ≠ 0) {T : Ω → F} {Y : ι → Ω → E}
    (hT : AEStronglyMeasurable T P) (hle : ∀ ω, ‖T ω‖ ≤ ∑ i, ‖Y i ω‖)
    (hY : ∀ i, MemLp (Y i) q P) {β : ℝ} (hβ : ∀ i, ∫ ω, ‖Y i ω‖ ^ q ∂P ≤ β) :
    Integrable (fun ω => ‖T ω‖ ^ q) P ∧
      ∫ ω, ‖T ω‖ ^ q ∂P ≤ (Fintype.card ι : ℝ) ^ q * (Fintype.card ι * β) := by
  have hpt : ∀ ω, ‖T ω‖ ^ q ≤ (Fintype.card ι : ℝ) ^ q * ∑ i, ‖Y i ω‖ ^ q := fun ω => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hle ω) q).trans ?_
    rcases isEmpty_or_nonempty ι with h | h
    · simp [hq]
    obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => ‖Y i ω‖) univ_nonempty
    have h1 : ∑ i, ‖Y i ω‖ ≤ Fintype.card ι * ‖Y j ω‖ := by
      simpa using sum_le_card_nsmul univ _ _ hj
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) h1 q).trans ?_
    rw [mul_pow]
    gcongr
    exact single_le_sum (f := fun i => ‖Y i ω‖ ^ q) (fun _ _ => by positivity) (mem_univ j)
  have hi : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ q) P := fun i => (hY i).integrable_norm_pow hq
  have hsum : Integrable (fun ω => (Fintype.card ι : ℝ) ^ q * ∑ i, ‖Y i ω‖ ^ q) P :=
    (integrable_finsetSum _ fun i _ => hi i).const_mul _
  have hint : Integrable (fun ω => ‖T ω‖ ^ q) P :=
    hsum.mono' (hT.norm.pow q) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt ω)
  refine ⟨hint, (integral_mono hint hsum hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  gcongr
  simpa using sum_le_card_nsmul univ _ _ fun i _ => hβ i

/-- The operator norm is at most the sum over the standard basis. -/
private theorem flowMoment_opNorm_le_sum
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖T‖ ≤ ∑ i, ‖T (EuclideanSpace.single i 1)‖ := by
  refine T.opNorm_le_bound (sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  rw [map_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]
  gcongr
  exact PiLp.norm_apply_le v i

/-- Directional derivatives minus their initial value, along a sequence of times. -/
private theorem flowMoment_fderiv_sub_steps [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ s t : ℝ≥0, s₀ ≤ s → t ≤ Λ → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ t) →
      ∀ x v : EuclideanSpace ℝ (Fin d),
      MemLp (fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v - v) q P ∧
      ∫ ω, ‖fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v - v‖ ^ q ∂P ≤
        C * ((t - s : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) * ‖v‖ ^ q := by
  obtain ⟨c, hc, hjet⟩ := h.exists_lintegral_jet_le q
  set B' := max B 1 with hB'
  have hB'1 : (1 : ℝ) ≤ B' := le_max_right _ _
  obtain ⟨C, hC, hrec⟩ := flowMoment_recursion_le
    (F := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (G := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) P d hq
    (K := (2 * B') ^ q * c) (by positivity) (Λ : ℝ)
  refine ⟨C, hC, fun b hb s t hs ht N τ hτ x v => ?_⟩
  have hτ' : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ := fun k hk =>
    ⟨hs.trans (hτ k hk).1, (hτ k hk).2.1, (hτ k hk).2.2.trans ht⟩
  obtain ⟨𝒢, h𝒢⟩ := h.exists_filtration_steps hτ'
  have hV : ∀ u ω, Differentiable ℝ (V u ω) := fun u ω =>
    (h.smooth u ω).differentiable (by norm_num)
  set X : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω => flowEuler V b ((List.range (k + 1)).map τ) ω x with hXdef
  set Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω => fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) x v - v with hZdef
  set δ : ℕ → ℝ := fun k => ((τ (k + 1) - τ k : ℝ≥0) : ℝ) with hδdef
  have hsum : ∑ k ∈ range N, δ k ≤ ((t - s : ℝ≥0) : ℝ) := flowEuler_sum_steps_le hτ
  have hX : ∀ k < N, Measurable[𝓕 (τ k)] (X k) := fun k hk =>
    h.measurable_flowEuler_steps hτ' x k hk.le
  have hZ : ∀ k < N, Measurable[𝓕 (τ k)] (Z k) := fun k hk =>
    (continuous_id.sub continuous_const).measurable.comp
      (h.measurable_fderiv_flowEuler_steps (b := b) hτ' x v k hk.le)
  have hf := fun k => flowDriver_stronglyMeasurable_increment_iSup (V := V) (τ k) (τ (k + 1))
  have hfield := fun k (hk : k < N) => h.measurable_indep_field (hτ' k hk).1 (hτ' k hk).2.1
    (hτ' k hk).2.2 (A := fun ω (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) p.1)
    (fun p => (h.stronglyMeasurable_jets _ _ (hf k) p.1 0).1.measurable)
  have hcont : ∀ k ω, Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) p.1 := fun k ω =>
    ((h.contDiff_increment _ _ ω).continuous_fderiv (by norm_num)).comp continuous_fst
  have hZ0 : Z 0 = fun _ => 0 := funext fun ω => by
    have e0 : flowEuler V b ((List.range (0 + 1)).map τ) ω = id := rfl
    simp only [hZdef, e0, fderiv_id, ContinuousLinearMap.id_apply, sub_self]
  have key := hrec 𝒢 δ N (fun k ω => (X k ω, Z k ω))
    (fun k ω p => fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) p.1) Prod.snd
    (fun k p => b (τ k) (τ (k + 1)) •
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (p.2 + v))
    Z (fun _ _ => ‖v‖) (‖v‖ ^ q)
    (fun k _ => NNReal.coe_nonneg _)
    (hsum.trans (NNReal.coe_le_coe.2 (tsub_le_self.trans ht)))
    continuous_snd
    (fun _ _ => by fun_prop)
    (fun k hk => by rw [h𝒢 k hk]; exact (hX k hk).prodMk (hZ k hk))
    (fun k _ => hcont k) (fun k hk => (hfield k hk).1)
    (fun k hk => by rw [h𝒢 k hk]; exact (hfield k hk).2)
    (fun k hk p =>
      (h.integral_jets_eq_zero (hτ' k hk).1 (hτ' k hk).2.1 (hτ' k hk).2.2 p.1).2.1)
    (fun _ _ _ => rfl)
    (fun k _ ω => by
      simp only [hZdef, hXdef, fderiv_flowEuler_map_range_succ hV, mul_apply_eq_comp, add_apply,
        one_apply_eq_self, smul_apply, ContinuousLinearMap.apply_apply, sub_add_cancel]
      abel)
    (by rw [hZ0]; exact MemLp.zero)
    (fun _ _ => measurable_const) (fun _ _ _ => norm_nonneg _) (fun _ _ => integrable_const _)
    (fun _ _ => by simp)
    (fun k hk m hm H hH => by
      rw [h𝒢 k hk] at hH
      have hmq : m ≤ q := by omega
      obtain ⟨hu, huu', hu'⟩ := hτ' k hk
      have hJ := h.enorm_field_bound hu huu' hu'
        (A := fun ω (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
          fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) p.1)
        (fun p => (h.stronglyMeasurable_jets _ _ (hf k) p.1 0).1.measurable) (hcont k) (m := m)
        (w := fun _ => ENNReal.ofReal (c * δ k ^ ((m : ℝ) / 2)) * 1)
        (fun p => by rw [mul_one]; exact (hjet m hm _ _ hu huu' hu' p.1 p.1).2.1)
        ((hX k hk).prodMk (hZ k hk))
      set J : Ω → ℝ≥0∞ := fun ω =>
        ‖fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (X k ω)‖ₑ with hJdef
      refine flowMoment_lintegral_le (h.le (τ k)) hmq hB'1 hc (δ := δ k ^ ((m : ℝ) / 2))
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (J₁ := J) (J₂ := J)
        (z₁ := fun ω => ‖Z k ω‖ₑ) (z₂ := fun _ => ‖v‖ₑ) (W₁ := 1) (W₂ := 1) (fun ω => ?_)
        hJ.1 hJ.1 (continuous_enorm.measurable.comp (hZ k hk)) measurable_const
        measurable_const measurable_const hH hJ.2 hJ.2 (fun ω => by simp)
      simp only [smul_apply, ContinuousLinearMap.apply_apply]
      refine (flowMoment_enorm_smul_le ((hb _ _ hu huu' hu').trans (le_max_left B 1)) _).trans ?_
      gcongr
      rw [← mul_add]
      exact (ContinuousLinearMap.le_opENorm _ _).trans (by gcongr; exact enorm_add_le _ _))
  refine ⟨key.1, key.2.trans ?_⟩
  have e : ∫ ω, ‖Z 0 ω‖ ^ q ∂P = 0 := by simp [hZ0, show q ≠ 0 by omega]
  rw [e, zero_add, mul_assoc]
  gcongr

/-- Directional derivatives are bounded in `L^q`, uniformly along sequences of times. -/
theorem flowMoment_fderiv_steps [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      ∀ x v : EuclideanSpace ℝ (Fin d),
      MemLp (fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v) q P ∧
      ∫ ω, ‖fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v‖ ^ q ∂P ≤
        C * ‖v‖ ^ q := by
  obtain ⟨C, hC, hsub⟩ := flowMoment_fderiv_sub_steps h B hq
  set L := ((Λ - s₀ : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) with hL
  have hL0 : 0 ≤ L := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  refine ⟨2 ^ (q - 1) * (C * L + 1), by positivity, fun b hb N τ hτ x v => ?_⟩
  have key := hsub b hb s₀ Λ le_rfl le_rfl N τ hτ x v
  set D : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v with hD
  have hDm : MemLp D q P := by
    have e : D = (fun ω => D ω - v) + fun _ => v := by
      funext ω
      simp
    rw [e]
    exact key.1.add (memLp_const v)
  have hDi : Integrable (fun ω => ‖D ω‖ ^ q) P := hDm.integrable_norm_pow (by omega)
  have hsi : Integrable (fun ω => ‖D ω - v‖ ^ q) P := key.1.integrable_norm_pow (by omega)
  refine ⟨hDm, ?_⟩
  have hpt : ∀ ω, ‖D ω‖ ^ q ≤ 2 ^ (q - 1) * (‖D ω - v‖ ^ q + ‖v‖ ^ q) := fun ω => by
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ q).trans
      (add_pow_le (norm_nonneg _) (norm_nonneg _) q)
    simpa using norm_add_le (D ω - v) v
  refine (integral_mono hDi ((hsi.add (integrable_const _)).const_mul _) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hsi (integrable_const _), integral_const,
    probReal_univ, one_smul, mul_assoc, add_mul, one_mul]
  gcongr
  exact key.2

/-- Cauchy–Schwarz for the product of two norms, in the form of the forcing terms. -/
theorem flowMoment_mul_norm_pow {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure P] {q : ℕ}
    (hq : q ≠ 0) {a e : Ω → E} (ha : MemLp a (2 * q : ℕ) P) (he : MemLp e (2 * q : ℕ) P)
    {α β : ℝ} (hα : ∫ ω, ‖a ω‖ ^ (2 * q) ∂P ≤ α) (hβ : ∫ ω, ‖e ω‖ ^ (2 * q) ∂P ≤ β) :
    Integrable (fun ω => (‖a ω‖ * ‖e ω‖) ^ q) P ∧
      ∫ ω, (‖a ω‖ * ‖e ω‖) ^ q ∂P ≤ √α * √β := by
  have h2 : ∀ f : Ω → E, MemLp f (2 * q : ℕ) P → MemLp (fun ω => ‖f ω‖ ^ q) 2 P := fun f hf => by
    refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.norm.pow q)).2 ?_
    refine (hf.integrable_norm_pow (by omega)).congr (.of_forall fun ω => ?_)
    simp only [Pi.pow_apply, ← pow_mul, mul_comm q 2]
  have ha2 := h2 a ha
  have he2 := h2 e he
  simp only [mul_pow]
  refine ⟨ha2.integrable_mul he2, ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (f := fun ω => ‖a ω‖ ^ q) (g := fun ω => ‖e ω‖ ^ q)
    (.of_forall fun _ => by positivity) (.of_forall fun _ => by positivity)
    (by simpa using ha2) (by simpa using he2)
  simp only [Real.rpow_two, ← pow_mul, mul_comm q 2, ← Real.sqrt_eq_rpow] at hh
  exact hh.trans (by gcongr)

/-- Two-point bound for directional derivatives along sequences of times. -/
private theorem flowMoment_fderiv_twoPoint_steps [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      ∀ x y v : EuclideanSpace ℝ (Fin d),
      MemLp (fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v -
        fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) y v) q P ∧
      ∫ ω, ‖fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v -
        fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) y v‖ ^ q ∂P ≤
        C * ‖x - y‖ ^ q * ‖v‖ ^ q := by
  obtain ⟨c, hc, hjet⟩ := h.exists_lintegral_jet_le q
  set B' := max B 1 with hB'
  have hB'1 : (1 : ℝ) ≤ B' := le_max_right _ _
  have hq2 : 2 ≤ 2 * q := by omega
  obtain ⟨C₁, hC₁, hpos⟩ := flowMoment_twoPoint_steps h B hq2
  obtain ⟨C₂, hC₂, hjac⟩ := flowMoment_fderiv_steps h B hq2
  obtain ⟨C, hC, hrec⟩ := flowMoment_recursion_le
    (F := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (G := (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) P d hq
    (K := (2 * B') ^ q * c) (by positivity) (Λ : ℝ)
  refine ⟨C * (Λ : ℝ) ^ ((q : ℝ) / 2) * (√C₁ * √C₂), by positivity,
    fun b hb N τ hτ x y v => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := h.exists_filtration_steps hτ
  have hV : ∀ u ω, Differentiable ℝ (V u ω) := fun u ω =>
    (h.smooth u ω).differentiable (by norm_num)
  set X : EuclideanSpace ℝ (Fin d) → ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun z k ω => flowEuler V b ((List.range (k + 1)).map τ) ω z with hXdef
  set D : EuclideanSpace ℝ (Fin d) → ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun z k ω => fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) z v with hDdef
  set δ : ℕ → ℝ := fun k => ((τ (k + 1) - τ k : ℝ≥0) : ℝ) with hδdef
  have hsum : ∑ k ∈ range N, δ k ≤ (Λ : ℝ) :=
    (flowEuler_sum_steps_le (s := s₀) (t := Λ) hτ).trans (NNReal.coe_le_coe.2 tsub_le_self)
  have hX : ∀ z, ∀ k < N, Measurable[𝓕 (τ k)] (X z k) := fun z k hk =>
    h.measurable_flowEuler_steps hτ z k hk.le
  have hD : ∀ z, ∀ k < N, Measurable[𝓕 (τ k)] (D z k) := fun z k hk =>
    h.measurable_fderiv_flowEuler_steps hτ z v k hk.le
  have hZm : ∀ k < N, Measurable[𝓕 (τ k)] fun ω => D x k ω - D y k ω := fun k hk =>
    (continuous_fst.sub continuous_snd).measurable.comp ((hD x k hk).prodMk (hD y k hk))
  have hXX : ∀ k < N, Measurable[𝓕 (τ k)] fun ω => ‖X x k ω - X y k ω‖ := fun k hk =>
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.comp
      ((hX x k hk).prodMk (hX y k hk))
  have hforce : ∀ k < N,
      Integrable (fun ω => (‖X x k ω - X y k ω‖ * ‖D y k ω‖) ^ q) P ∧
      ∫ ω, (‖X x k ω - X y k ω‖ * ‖D y k ω‖) ^ q ∂P ≤
        √C₁ * √C₂ * ‖x - y‖ ^ q * ‖v‖ ^ q := by
    intro k hk
    have hτk : ∀ j < k, s₀ ≤ τ j ∧ τ j ≤ τ (j + 1) ∧ τ (j + 1) ≤ Λ := fun j hj =>
      hτ j (hj.trans hk)
    have h1 := hpos b hb k τ hτk x y
    have h2 := hjac b hb k τ hτk y v
    have h3 := flowMoment_mul_norm_pow (P := P) (show q ≠ 0 by omega) h1.1 h2.1 h1.2 h2.2
    refine ⟨h3.1, h3.2.trans_eq ?_⟩
    have hs : ∀ r : ℝ, 0 ≤ r → √(r ^ (2 * q)) = r ^ q := fun r hr => by
      rw [mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg hr q)]
    rw [Real.sqrt_mul hC₁, Real.sqrt_mul hC₂, hs _ (norm_nonneg _), hs _ (norm_nonneg _)]
    ring
  have hf := fun k => flowDriver_stronglyMeasurable_increment_iSup (V := V) (τ k) (τ (k + 1))
  set A : ℕ → Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun k ω p => (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) p.1,
      fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) p.2.1) with hAdef
  have hfield := fun k (hk : k < N) => h.measurable_indep_field (hτ k hk).1 (hτ k hk).2.1
    (hτ k hk).2.2 (A := A k)
    (fun p => (h.stronglyMeasurable_jets _ _ (hf k) p.1 0).1.measurable.prodMk
      (h.stronglyMeasurable_jets _ _ (hf k) p.2.1 0).1.measurable)
  have hcont : ∀ k ω, Continuous (A k ω) := fun k ω =>
    (((h.contDiff_increment _ _ ω).continuous_fderiv (by norm_num)).comp continuous_fst).prodMk
      (((h.contDiff_increment _ _ ω).continuous_fderiv (by norm_num)).comp
        (continuous_fst.comp continuous_snd))
  have hYm : ∀ k < N, Measurable[𝓕 (τ k)]
      fun ω => (X x k ω, X y k ω, D x k ω - D y k ω, D y k ω) := fun k hk =>
    (hX x k hk).prodMk ((hX y k hk).prodMk ((hZm k hk).prodMk (hD y k hk)))
  set ap := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
    (E := EuclideanSpace ℝ (Fin d)) with hap
  set π₁ := ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) with hπ₁
  set π₂ := ContinuousLinearMap.snd ℝ
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) with hπ₂
  have hZ0 : ∀ ω, D x 0 ω - D y 0 ω = 0 := fun ω => by
    have e0 : flowEuler V b ((List.range (0 + 1)).map τ) ω = id := rfl
    simp only [hDdef, e0, fderiv_id, sub_self]
  have key := hrec 𝒢 δ N (fun k ω => (X x k ω, X y k ω, D x k ω - D y k ω, D y k ω)) A
    (fun p => p.2.2.1)
    (fun k p => b (τ k) (τ (k + 1)) •
      ((ap p.2.2.1).comp π₁ + (ap p.2.2.2).comp (π₁ - π₂)))
    (fun k ω => D x k ω - D y k ω) (fun k ω => ‖X x k ω - X y k ω‖ * ‖D y k ω‖)
    (√C₁ * √C₂ * ‖x - y‖ ^ q * ‖v‖ ^ q)
    (fun k _ => NNReal.coe_nonneg _) hsum
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (fun _ _ => continuous_clm_apply.2 fun g => by
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, hap,
        ContinuousLinearMap.apply_apply]
      fun_prop)
    (fun k hk => by rw [h𝒢 k hk]; exact hYm k hk)
    (fun k _ => hcont k) (fun k hk => (hfield k hk).1)
    (fun k hk => by rw [h𝒢 k hk]; exact (hfield k hk).2)
    (fun k hk p => by
      obtain ⟨hu, huu', hu'⟩ := hτ k hk
      have h1 := (h.integral_jets_eq_zero hu huu' hu' p.1).2.1
      have h2 := (h.integral_jets_eq_zero hu huu' hu' p.2.1).2.1
      exact ⟨h1.1.prodMk h2.1, by
        rw [hAdef, integral_pair h1.1 h2.1, h1.2, h2.2, Prod.mk_zero_zero]⟩)
    (fun _ _ _ => rfl)
    (fun k _ ω => by
      simp only [hAdef, hap, hπ₁, hπ₂, hDdef, hXdef, fderiv_flowEuler_map_range_succ hV,
        mul_apply_eq_comp, add_apply, one_apply_eq_self, smul_apply, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_sub]
      module)
    (by simp only [hZ0]; exact MemLp.zero)
    (fun k hk => by
      rw [h𝒢 k hk]
      exact (hXX k hk).mul (continuous_norm.measurable.comp (hD y k hk)))
    (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun k hk => (hforce k hk).1) (fun k hk => (hforce k hk).2)
    (fun k hk m hm H hH => by
      rw [h𝒢 k hk] at hH
      have hmq : m ≤ q := by omega
      obtain ⟨hu, huu', hu'⟩ := hτ k hk
      set c' := ENNReal.ofReal (c * δ k ^ ((m : ℝ) / 2)) with hc'
      have hJ₁ := h.enorm_field_bound hu huu' hu' (A := fun ω p => (A k ω p).1)
        (fun p => (h.stronglyMeasurable_jets _ _ (hf k) p.1 0).1.measurable)
        (fun ω => continuous_fst.comp (hcont k ω)) (m := m) (w := fun _ => c' * 1)
        (fun p => by rw [mul_one]; exact (hjet m hm _ _ hu huu' hu' p.1 p.1).2.1) (hYm k hk)
      have hJ₂ := h.enorm_field_bound hu huu' hu' (A := fun ω p => (A k ω p).1 - (A k ω p).2)
        (fun p => ((h.stronglyMeasurable_jets _ _ (hf k) p.1 0).1.sub
          (h.stronglyMeasurable_jets _ _ (hf k) p.2.1 0).1).measurable)
        (fun ω => (continuous_fst.comp (hcont k ω)).sub (continuous_snd.comp (hcont k ω)))
        (m := m) (w := fun p => c' * ‖p.1 - p.2.1‖ₑ ^ m)
        (fun p => (hjet m hm _ _ hu huu' hu' p.1 p.2.1).2.2.2.2.trans_eq (by
          rw [hc', ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg (NNReal.coe_nonneg _) _)),
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])) (hYm k hk)
      have hW : Measurable[𝓕 (τ k)] fun ω => ‖X x k ω - X y k ω‖ₑ ^ m :=
        ((ENNReal.continuous_pow m).comp (continuous_enorm.comp
          (continuous_fst.sub continuous_snd))).measurable.comp
          ((hX x k hk).prodMk (hX y k hk))
      refine flowMoment_lintegral_le (h.le (τ k)) hmq hB'1 hc (δ := δ k ^ ((m : ℝ) / 2))
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        (J₁ := fun ω => ‖(A k ω (X x k ω, X y k ω, D x k ω - D y k ω, D y k ω)).1‖ₑ)
        (J₂ := fun ω => ‖(A k ω (X x k ω, X y k ω, D x k ω - D y k ω, D y k ω)).1 -
          (A k ω (X x k ω, X y k ω, D x k ω - D y k ω, D y k ω)).2‖ₑ)
        (z₁ := fun ω => ‖D x k ω - D y k ω‖ₑ) (z₂ := fun ω => ‖D y k ω‖ₑ)
        (W₁ := 1) (W₂ := fun ω => ‖X x k ω - X y k ω‖ₑ ^ m) (fun ω => ?_)
        hJ₁.1 hJ₂.1
        (continuous_enorm.measurable.comp (hZm k hk))
        (continuous_enorm.measurable.comp (hD y k hk)) measurable_const hW hH
        hJ₁.2 hJ₂.2 (fun ω => ?_)
      · simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
          hap, hπ₁, hπ₂, ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd']
        refine (flowMoment_enorm_smul_le ((hb _ _ hu huu' hu').trans (le_max_left B 1)) _).trans ?_
        gcongr
        refine (enorm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opENorm _ _) ?_)
        rw [← sub_apply]
        exact ContinuousLinearMap.le_opENorm _ _
      · rw [enorm_mul, enorm_norm, enorm_norm, mul_pow, Pi.one_apply, one_mul])
  refine ⟨key.1, key.2.trans ?_⟩
  have e : ∫ ω, ‖D x 0 ω - D y 0 ω‖ ^ q ∂P = 0 := by simp [hZ0, show q ≠ 0 by omega]
  rw [e, zero_add]
  have hS : (∑ k ∈ range N, δ k) ^ ((q : ℝ) / 2) ≤ (Λ : ℝ) ^ ((q : ℝ) / 2) :=
    Real.rpow_le_rpow (sum_nonneg fun _ _ => NNReal.coe_nonneg _) hsum (by positivity)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hS (by positivity)) hC).trans_eq ?_
  ring

/-- Measurability of the Jacobian of an Euler composition along a sequence of times. -/
private theorem IsFlowDriver.stronglyMeasurable_fderiv_flowEuler_steps (h : IsFlowDriver P 𝓕 s₀ Λ V)
    {b : ℝ≥0 → ℝ≥0 → ℝ} {N : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x :=
  measurable_fderiv_comp
    (fun ω => contDiff_flowEuler (fun u ω => (h.smooth u ω).of_le (by norm_num)) _ ω)
    (fun y => ((h.measurable_flowEuler_steps hτ y N le_rfl).mono (h.le _)
      le_rfl).stronglyMeasurable) measurable_const

/-- `E ‖Dφ^π(x) - 1‖^q ≤ C (t - s)^{q/2}` for the lists `π` increasing in `[s, t]`. -/
theorem IsFlowDriver.exists_moment_fderiv_flowEuler_sub_one_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, ∀ b : ℝ≥0 → ℝ≥0 → ℝ, (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → ∀ s t : ℝ≥0, s₀ ≤ s → t ≤ Λ →
      (∀ u ∈ π, u ∈ Set.Icc s t) → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖fderiv ℝ (flowEuler V b π ω) x - 1‖ ^ q) P ∧
      ∫ ω, ‖fderiv ℝ (flowEuler V b π ω) x - 1‖ ^ q ∂P ≤
        C * ((t - s : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) := by
  obtain ⟨C, _, hC⟩ := flowMoment_fderiv_sub_steps h B hq
  refine ⟨(d : ℝ) ^ q * (d * C), fun b hb π hπ s t hs ht hmem x => ?_⟩
  obtain ⟨N, τ, hτ, e⟩ := flowEuler_exists_steps (Ω := Ω) (d := d) hπ hmem
  have hτ' : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ := fun k hk =>
    ⟨hs.trans (hτ k hk).1, (hτ k hk).2.1, (hτ k hk).2.2.trans ht⟩
  have key := fun i : Fin d => hC b hb s t hs ht N τ hτ x (EuclideanSpace.single i 1)
  have hsum := flowMoment_norm_pow_le_sum (P := P) (q := q) (by omega)
    (T := fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x - 1)
    ((h.stronglyMeasurable_fderiv_flowEuler_steps hτ' x).sub
      stronglyMeasurable_const).aestronglyMeasurable
    (fun ω => (flowMoment_opNorm_le_sum _).trans_eq
      (by simp only [sub_apply, one_apply_eq_self]))
    (fun i => (key i).1) (β := C * ((t - s : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2))
    (fun i => (key i).2.trans_eq (by simp))
  simp only [e]
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  rw [Fintype.card_fin]
  ring

/-- `E ‖Dφ^π(x)‖^q ≤ C` for the lists `π` increasing in `[s₀, Λ]`. -/
theorem IsFlowDriver.exists_moment_fderiv_flowEuler_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, ∀ b : ℝ≥0 → ℝ≥0 → ℝ, (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → (∀ u ∈ π, u ∈ Set.Icc s₀ Λ) →
      ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖fderiv ℝ (flowEuler V b π ω) x‖ ^ q) P ∧
      ∫ ω, ‖fderiv ℝ (flowEuler V b π ω) x‖ ^ q ∂P ≤ C := by
  obtain ⟨C, _, hC⟩ := flowMoment_fderiv_steps h B hq
  refine ⟨(d : ℝ) ^ q * (d * C), fun b hb π hπ hmem x => ?_⟩
  obtain ⟨N, τ, hτ, e⟩ := flowEuler_exists_steps (Ω := Ω) (d := d) hπ hmem
  have key := fun i : Fin d => hC b hb N τ hτ x (EuclideanSpace.single i 1)
  have hsum := flowMoment_norm_pow_le_sum (P := P) (q := q) (by omega)
    (h.stronglyMeasurable_fderiv_flowEuler_steps (b := b) hτ x).aestronglyMeasurable
    (fun ω => flowMoment_opNorm_le_sum _) (fun i => (key i).1) (β := C)
    (fun i => (key i).2.trans_eq (by simp))
  simp only [e]
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  rw [Fintype.card_fin]

/-- `E ‖Dφ^π(x) - Dφ^π(y)‖^q ≤ C |x - y|^q` for the lists `π` increasing in `[s₀, Λ]`. -/
theorem IsFlowDriver.exists_moment_fderiv_flowEuler_sub_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, ∀ b : ℝ≥0 → ℝ≥0 → ℝ, (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ π : List ℝ≥0, π.Pairwise (· ≤ ·) → (∀ u ∈ π, u ∈ Set.Icc s₀ Λ) →
      ∀ x y : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω =>
        ‖fderiv ℝ (flowEuler V b π ω) x - fderiv ℝ (flowEuler V b π ω) y‖ ^ q) P ∧
      ∫ ω, ‖fderiv ℝ (flowEuler V b π ω) x - fderiv ℝ (flowEuler V b π ω) y‖ ^ q ∂P ≤
        C * ‖x - y‖ ^ q := by
  obtain ⟨C, _, hC⟩ := flowMoment_fderiv_twoPoint_steps h B hq
  refine ⟨(d : ℝ) ^ q * (d * C), fun b hb π hπ hmem x y => ?_⟩
  obtain ⟨N, τ, hτ, e⟩ := flowEuler_exists_steps (Ω := Ω) (d := d) hπ hmem
  have key := fun i : Fin d => hC b hb N τ hτ x y (EuclideanSpace.single i 1)
  have hsum := flowMoment_norm_pow_le_sum (P := P) (q := q) (by omega)
    (T := fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x -
      fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) y)
    ((h.stronglyMeasurable_fderiv_flowEuler_steps hτ x).sub
      (h.stronglyMeasurable_fderiv_flowEuler_steps hτ y)).aestronglyMeasurable
    (fun ω => (flowMoment_opNorm_le_sum _).trans_eq (by simp only [sub_apply]))
    (fun i => (key i).1) (β := C * ‖x - y‖ ^ q)
    (fun i => (key i).2.trans_eq (by simp))
  simp only [e]
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  rw [Fintype.card_fin]
  ring

end MatrixChaos
