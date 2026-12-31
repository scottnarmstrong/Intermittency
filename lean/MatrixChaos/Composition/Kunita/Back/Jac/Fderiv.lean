module

public import MatrixChaos.Composition.Kunita.Back.Jac.Orth
import MatrixChaos.Composition.Moments.Jets
import MatrixChaos.Composition.Moments.Steps

/-! # Sums of derivatives of increments at adapted points

For a flow driver `V`, times `τ`, points `Z_k` and vectors `r_k` known at time `τ k`, the sum of
`D(V_{τ(k+1)} - V_{τ k})(Z_k) r_k` has second moment at most `A ∑ δ_k E‖r_k‖²`, and the sum of the
differences `(D Δ_k(Z_k) - D Δ_k(Z'_k)) r_k` at most `A ∑ δ_k E[‖r_k‖² ‖Z_k - Z'_k‖²]`
(`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- A weighted second moment as a lintegral. -/
theorem lintegral_enorm_sq_mul_ofReal {E : Type*} [NormedAddCommGroup E] {r : Ω → E} {g : Ω → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) (hint : Integrable (fun ω => ‖r ω‖ ^ 2 * g ω) P) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ ω, ‖r ω‖ₑ ^ 2 * ENNReal.ofReal (c * g ω) ∂P =
      ENNReal.ofReal (c * ∫ ω, ‖r ω‖ ^ 2 * g ω ∂P) := by
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul c)
    (.of_forall fun ω => by have := hg ω; positivity)]
  refine lintegral_congr fun ω => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
/-- The derivative of an increment: continuity, centring and the two-point bound with one constant. -/
private theorem fderiv_increment_data (h : IsFlowDriver P 𝓕 s₀ Λ V) (u u' : ℝ≥0) :
    (∀ y, Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V u' ω x - V u ω x) inferInstance]
      fun ω => fderiv ℝ (fun z => V u' ω z - V u ω z) y) ∧
    ∀ ω, Continuous (fderiv ℝ (fun z => V u' ω z - V u ω z)) :=
  ⟨fun y => (h.stronglyMeasurable_jets u u' (flowDriver_stronglyMeasurable_increment_iSup u u' ·)
    y 0).1.measurable, fun ω => (h.contDiff_increment u u' ω).continuous_fderiv (by norm_num)⟩

/-- **The sum of derivatives of increments at adapted points.** -/
theorem IsFlowDriver.exists_integral_norm_sum_fderiv_sq_le (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {N : ℕ} {τ : ℕ → ℝ≥0},
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      ∀ (Z r : ℕ → Ω → EuclideanSpace ℝ (Fin d)), (∀ k < N, Measurable[𝓕 (τ k)] (Z k)) →
      (∀ k < N, Measurable[𝓕 (τ k)] (r k)) → (∀ k < N, MemLp (r k) 2 P) →
      MemLp (fun ω => ∑ k ∈ range N,
        fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (Z k ω) (r k ω)) 2 P ∧
      ∫ ω, ‖∑ k ∈ range N, fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (Z k ω) (r k ω)‖ ^ 2
          ∂P ≤ A * ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) * ∫ ω, ‖r k ω‖ ^ 2 ∂P := by
  obtain ⟨c, hc0, hc⟩ := h.exists_lintegral_jet_le 2
  refine ⟨c, hc0, fun {N τ} hτ Z r hZ hr hrL => ?_⟩
  have hint : ∀ k < N, Integrable (fun ω => ‖r k ω‖ ^ 2 * 1) P := fun k hk => by
    simpa using (memLp_two_iff_integrable_sq_norm (hrL k hk).aestronglyMeasurable).1 (hrL k hk)
  have hnn : ∀ k, 0 ≤ c * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) := fun k => by positivity
  have key := h.integral_norm_sum_fieldTerm_le hτ (X := EuclideanSpace ℝ (Fin d))
    (A := fun k ω y => fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y)
    (w := fun k _ => ENNReal.ofReal (c * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) * 1)) (Y := Z) (r := r)
    (fun k _ => (fderiv_increment_data h _ _).1) (fun k _ => (fderiv_increment_data h _ _).2)
    (fun k hk y => by
      have := (h.integral_jets_eq_zero (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 y).2.1
      exact ⟨this.1, this.2⟩)
    (fun k hk y => by
      have := (hc 2 (Or.inl rfl) _ _ (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 y y).2.1
      simpa using this)
    hZ hr (fun k hk => by
      rw [lintegral_enorm_sq_mul_ofReal (fun _ => zero_le_one) (hint k hk) (hnn k)]
      exact ENNReal.ofReal_ne_top)
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [lintegral_enorm_sq_mul_ofReal (fun _ => zero_le_one) (hint k (mem_range.1 hk)) (hnn k),
    ENNReal.toReal_ofReal (by have := hnn k; positivity)]
  simp only [mul_one]
  ring

/-- **The sum of differences of derivatives of increments at two sets of adapted points.** -/
theorem IsFlowDriver.exists_integral_norm_sum_fderiv_sub_sq_le (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {N : ℕ} {τ : ℕ → ℝ≥0},
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      ∀ (Z Z' r : ℕ → Ω → EuclideanSpace ℝ (Fin d)), (∀ k < N, Measurable[𝓕 (τ k)] (Z k)) →
      (∀ k < N, Measurable[𝓕 (τ k)] (Z' k)) → (∀ k < N, Measurable[𝓕 (τ k)] (r k)) →
      (∀ k < N, Integrable (fun ω => ‖r k ω‖ ^ 2 * ‖Z k ω - Z' k ω‖ ^ 2) P) →
      MemLp (fun ω => ∑ k ∈ range N,
        (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (Z k ω) -
          fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (Z' k ω)) (r k ω)) 2 P ∧
      ∫ ω, ‖∑ k ∈ range N, (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (Z k ω) -
          fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (Z' k ω)) (r k ω)‖ ^ 2 ∂P ≤
        A * ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) *
          ∫ ω, ‖r k ω‖ ^ 2 * ‖Z k ω - Z' k ω‖ ^ 2 ∂P := by
  obtain ⟨c, hc0, hc⟩ := h.exists_lintegral_jet_le 2
  refine ⟨c, hc0, fun {N τ} hτ Z Z' r hZ hZ' hr hint => ?_⟩
  have hnn : ∀ k, 0 ≤ c * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) := fun k => by positivity
  have hD := fun k (hk : k < N) => h.integral_jets_eq_zero (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2
  have key := h.integral_norm_sum_fieldTerm_le hτ (X := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (A := fun k ω p => fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) p.1 -
      fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) p.2)
    (w := fun k p => ENNReal.ofReal (c * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) * ‖p.1 - p.2‖ ^ 2))
    (Y := fun k ω => (Z k ω, Z' k ω)) (r := r)
    (fun k _ p => ((fderiv_increment_data h _ _).1 p.1).sub ((fderiv_increment_data h _ _).1 p.2))
    (fun k _ ω => ((fderiv_increment_data h _ _).2 ω).comp continuous_fst |>.sub
      (((fderiv_increment_data h _ _).2 ω).comp continuous_snd))
    (fun k hk p => by
      refine ⟨((hD k hk p.1).2.1.1).sub ((hD k hk p.2).2.1.1), ?_⟩
      rw [integral_sub (hD k hk p.1).2.1.1 (hD k hk p.2).2.1.1, (hD k hk p.1).2.1.2,
        (hD k hk p.2).2.1.2, sub_zero])
    (fun k hk p => by
      have := (hc 2 (Or.inl rfl) _ _ (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 p.1 p.2).2.2.2.2
      simpa using this)
    (fun k hk => (hZ k hk).prodMk (hZ' k hk)) hr (fun k hk => by
      rw [lintegral_enorm_sq_mul_ofReal (g := fun ω => ‖Z k ω - Z' k ω‖ ^ 2) (fun _ => by positivity)
        (hint k hk) (hnn k)]
      exact ENNReal.ofReal_ne_top)
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [lintegral_enorm_sq_mul_ofReal (g := fun ω => ‖Z k ω - Z' k ω‖ ^ 2) (fun _ => by positivity)
    (hint k (mem_range.1 hk)) (hnn k), ENNReal.toReal_ofReal (by
      have := hnn k
      have := integral_nonneg (μ := P) (f := fun ω => ‖r k ω‖ ^ 2 * ‖Z k ω - Z' k ω‖ ^ 2)
        fun ω => by positivity
      positivity)]
  ring

end MatrixChaos
