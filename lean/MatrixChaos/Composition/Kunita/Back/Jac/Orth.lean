module

public import MatrixChaos.Composition.Kunita.Back.Jac.Term
import MatrixChaos.Composition.Kunita.Sum.Orthogonal

/-! # Orthogonality for sums of weighted field terms

The terms `A_k(Y_k) r_k` of `IsFlowDriver.fieldTerm_data` are martingale differences along the
filtration `𝓕 (τ k)`: their sum has second moment at most the sum of the weighted second moments
`E[‖r_k‖² w_k(Y_k)]`, for unbounded vector weights `r_k` (`sections/07-pf-composition.tex:3`,
Kunita's isometry for the Jacobian sums).
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- The second moment of a square-integrable function as a lintegral. -/
theorem integral_norm_sq_eq_toReal_lintegral {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) :
    ∫ ω, ‖f ω‖ ^ 2 ∂P = (∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => by positivity)
    (by exact hf.norm.pow 2)]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Pythagoras for a sum of weighted field terms.** -/
theorem IsFlowDriver.integral_norm_sum_fieldTerm_le (h : IsFlowDriver P 𝓕 s₀ Λ V) {N : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
    [BorelSpace X]
    {A : ℕ → Ω → X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {w : ℕ → X → ℝ≥0∞} {Y : ℕ → Ω → X} {r : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hA : ∀ k < N, ∀ y, Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V (τ (k + 1)) ω x - V (τ k) ω x) inferInstance]
      fun ω => A k ω y)
    (hAc : ∀ k < N, ∀ ω, Continuous (A k ω))
    (hA0 : ∀ k < N, ∀ y, Integrable (fun ω => A k ω y) P ∧ ∫ ω, A k ω y ∂P = 0)
    (hw : ∀ k < N, ∀ y, ∫⁻ ω, ‖A k ω y‖ₑ ^ 2 ∂P ≤ w k y)
    (hY : ∀ k < N, Measurable[𝓕 (τ k)] (Y k)) (hr : ∀ k < N, Measurable[𝓕 (τ k)] (r k))
    (hfin : ∀ k < N, ∫⁻ ω, ‖r k ω‖ₑ ^ 2 * w k (Y k ω) ∂P ≠ ⊤) :
    MemLp (fun ω => ∑ k ∈ range N, A k ω (Y k ω) (r k ω)) 2 P ∧
      ∫ ω, ‖∑ k ∈ range N, A k ω (Y k ω) (r k ω)‖ ^ 2 ∂P ≤
        ∑ k ∈ range N, (∫⁻ ω, ‖r k ω‖ₑ ^ 2 * w k (Y k ω) ∂P).toReal := by
  have hd := fun k (hk : k < N) => h.fieldTerm_data (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2
    (hA k hk) (hAc k hk) (hA0 k hk) (hw k hk) (hY k hk) (hr k hk) (hfin k hk)
  have key := kunita_integral_norm_sum_sq (P := P) (𝓖 := fun k => 𝓕 (τ k)) (N := N)
    (fun k _ => h.le _) (fun k hk => h.mono _ _ (hτ k hk).1 (hτ k hk).2.1)
    (f := fun k ω => A k ω (Y k ω) (r k ω)) (fun k hk => (hd k hk).2.1)
    (fun k hk => (hd k hk).1.stronglyMeasurable) (fun k hk => (hd k hk).2.2.2)
  refine ⟨memLp_finsetSum _ fun k hk => (hd k (mem_range.1 hk)).2.1, key.le.trans ?_⟩
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_range.1 hk
  rw [integral_norm_sq_eq_toReal_lintegral ((hd k hk').2.1.aestronglyMeasurable)]
  exact ENNReal.toReal_mono (hfin k hk') (hd k hk').2.2.1

end MatrixChaos
