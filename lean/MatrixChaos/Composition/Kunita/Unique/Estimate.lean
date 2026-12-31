module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Kunita.Sum.Grid
public import MatrixChaos.Composition.Kunita.Unique.Cutoff
public import MatrixChaos.Frozen.Defs.fieldStochSum
import MatrixChaos.Composition.Kunita.Sum.Isometry

/-! # The second moment of a difference of two field sums, localised by the cutoff

For a flow driver `V` and two continuous adapted paths `X`, `X'`, the difference of the Riemann
sums `∑ c (τ_j) ΔV_j (X_{τ_j})` and `∑ c (τ_j) ΔV_j (X'_{τ_j})` agrees, on the event that both paths
stay in a ball on `[s, u]`, with an `L²` martingale transform whose second moment is at most
`A B² ∑ δ g (τ_j)`, where `g (r) = E ‖1_{ball r} (X_r - X'_r)‖²` (Kunita's isometry with two sets of
points: the conditional variance of the difference is `≤ A δ |X - X'|²` by the two-point jet bound;
`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Finset Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- A bounded measurable function supported on a measurable set has an integrable square norm. -/
theorem kunita_integrable_norm_indicator_sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {M : Set Ω} (hM : MeasurableSet M) {f : Ω → E} (hf : Measurable f) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ ω ∈ M, ‖f ω‖ ≤ C) :
    Integrable (fun ω => ‖M.indicator f ω‖ ^ 2) P := by
  refine Integrable.of_bound ((hf.indicator hM).norm.pow_const 2).aestronglyMeasurable (C ^ 2)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hω : ω ∈ M
  · rw [Set.indicator_of_mem hω]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC ω hω) 2
  · simp [Set.indicator_of_notMem hω, hC0]

theorem kunitaGrid_succ_sub (a b : ℝ≥0) (N k : ℕ) :
    kunitaGrid a b N (k + 1) - kunitaGrid a b N k = (b - a) / N := by
  simp only [kunitaGrid, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div, ← add_assoc,
    add_tsub_cancel_left]

/-- **The localised isometry for the difference of two sums.** -/
theorem IsFlowDriver.exists_integral_norm_sub_sum_le (h : IsFlowDriver P 𝓕 s Λ V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {c : ℝ≥0 → ℝ} {B : ℝ} {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {R : ℝ}
      {u : ℝ≥0}, u ∈ Icc s Λ → (∀ r ∈ Icc s Λ, |c r| ≤ B) → 0 ≤ R →
      (∀ r ∈ Icc s Λ, Measurable[𝓕 r] (X r)) → (∀ r ∈ Icc s Λ, Measurable[𝓕 r] (X' r)) →
      (∀ ω, ContinuousOn (fun r => X r ω) (Icc s Λ)) →
      (∀ ω, ContinuousOn (fun r => X' r ω) (Icc s Λ)) → ∀ N : ℕ,
      ∃ T : Ω → EuclideanSpace ℝ (Fin d), MemLp T 2 P ∧
        (∀ ω ∈ kunitaBall X X' R s u,
          T ω = fieldStochSum 0 c V X s u N ω - fieldStochSum 0 c V X' s u N ω) ∧
        ∫ ω, ‖T ω‖ ^ 2 ∂P ≤ A * B ^ 2 * ∑ j ∈ range N, (((u - s : ℝ≥0) : ℝ) / N) *
          ∫ ω, ‖(kunitaBall X X' R s (kunitaGrid s u N j)).indicator
            (fun ω => X (kunitaGrid s u N j) ω - X' (kunitaGrid s u N j) ω) ω‖ ^ 2 ∂P := by
  obtain ⟨A, hA0, hA⟩ := h.exists_integral_norm_sum_increment_sub_sq_le
  refine ⟨A, hA0, fun {c B X X' R u} hu hB hR hXm hXm' hXc hXc' N => ?_⟩
  set τ : ℕ → ℝ≥0 := kunitaGrid s u N with hτdef
  have hτ : ∀ k < N, s ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ := fun k hk =>
    ⟨le_kunitaGrid k, kunitaGrid_mono k.le_succ,
      (kunitaGrid_le hu.1 (Nat.succ_le_of_lt hk)).trans hu.2⟩
  have hτu : ∀ k ≤ N, τ k ∈ Icc s u := fun k hk => ⟨le_kunitaGrid k, kunitaGrid_le hu.1 hk⟩
  have hτΛ : ∀ k ≤ N, τ k ∈ Icc s Λ := fun k hk => ⟨(hτu k hk).1, (hτu k hk).2.trans hu.2⟩
  have hMs : ∀ k ≤ N, MeasurableSet[𝓕 (τ k)] (kunitaBall X X' R s (τ k)) := fun k hk =>
    measurableSet_kunitaBall
      (fun r hr => (hXm r ⟨hr.1, hr.2.trans (hτΛ k hk).2⟩).mono (h.mono r (τ k) hr.1 hr.2) le_rfl)
      (fun r hr => (hXm' r ⟨hr.1, hr.2.trans (hτΛ k hk).2⟩).mono (h.mono r (τ k) hr.1 hr.2) le_rfl)
      (fun ω => (hXc ω).mono (Icc_subset_Icc_right (hτΛ k hk).2))
      (fun ω => (hXc' ω).mono (Icc_subset_Icc_right (hτΛ k hk).2))
  set Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k => (kunitaBall X X' R s (τ k)).indicator (X (τ k)) with hZ
  set Z' : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k => (kunitaBall X X' R s (τ k)).indicator (X' (τ k)) with hZ'
  have hdiff : ∀ k ω, Z k ω - Z' k ω = (kunitaBall X X' R s (τ k)).indicator
      (fun ω => X (τ k) ω - X' (τ k) ω) ω := fun k ω => by
    by_cases hω : ω ∈ kunitaBall X X' R s (τ k) <;> simp [hZ, hZ', hω]
  have hint : ∀ k < N, Integrable (fun ω => ‖Z k ω - Z' k ω‖ ^ 2) P := fun k hk => by
    simp only [hdiff]
    refine kunita_integrable_norm_indicator_sq (h.le _ _ (hMs k hk.le))
      (((hXm _ (hτΛ k hk.le)).mono (h.le _) le_rfl).sub ((hXm' _ (hτΛ k hk.le)).mono (h.le _) le_rfl))
      (by positivity : 0 ≤ 2 * R) fun ω hω => ?_
    have := kunitaBall_norm_le (r := τ k) ⟨le_kunitaGrid k, le_rfl⟩ hω
    calc ‖X (τ k) ω - X' (τ k) ω‖ ≤ ‖X (τ k) ω‖ + ‖X' (τ k) ω‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [this.1, this.2]
  obtain ⟨hMem, hbound⟩ := hA (N := N) (τ := τ) hτ (fun k _ => c (τ k)) (fun _ => B) Z Z'
    (fun k _ => measurable_const) (fun k hk _ => hB _ (hτΛ k hk.le))
    (fun k hk => (hXm _ (hτΛ k hk.le)).indicator (hMs k hk.le))
    (fun k hk => (hXm' _ (hτΛ k hk.le)).indicator (hMs k hk.le)) hint
  refine ⟨_, hMem, fun ω hω => ?_, hbound.trans ?_⟩
  · simp only [fieldStochSum_zero, ← sum_sub_distrib, ← smul_sub]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have hω' := kunitaBall_anti (hτu k hk'.le).2 hω
    simp only [hZ, hZ', Set.indicator_of_mem hω']
    rfl
  · refine le_of_eq ?_
    rw [mul_assoc, ← mul_sum]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    simp only [hdiff, hτdef, kunitaGrid_succ_sub, NNReal.coe_div, NNReal.coe_natCast]

end MatrixChaos
