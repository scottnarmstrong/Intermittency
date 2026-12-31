module

public import MatrixChaos.Composition.Driver.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MatrixChaos.Composition.Kunita.Sum.Orthogonal
import MatrixChaos.Composition.L2.Freeze
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # The isometry for sums of a flow driver along adapted points

For a flow driver `V` on `[s₀, Λ]` and times `τ 0 ≤ … ≤ τ N`, a sum
`∑_k H_k (V_{τ (k+1)}(Z_k) - V_{τ k}(Z_k))` with `H_k` and `Z_k` known at time `τ k` and `|H_k| ≤ w_k`
has second moment at most `A ∑ w_k² (τ (k+1) - τ k)`, and with two sets of points
`A ∑ w_k² (τ (k+1) - τ k) E‖Z_k - Z'_k‖²` for the difference. The constant `A` depends only on the
driver (`sections/07-pf-composition.tex:3`, Kunita's isometry, Kun86 Thm 2.4.3).
-/

public section

open MeasureTheory Finset
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Weighted martingale differences: the orthogonality bound for `∑ H_k ξ_k`. -/
theorem kunita_weighted_sum_le (h : IsFlowDriver P 𝓕 s₀ Λ V) {N : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) {H : ℕ → Ω → ℝ} {w : ℕ → ℝ}
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hH : ∀ k < N, Measurable[𝓕 (τ k)] (H k))
    (hHw : ∀ k < N, ∀ ω, |H k ω| ≤ w k) (hξm : ∀ k < N, Measurable[𝓕 (τ (k + 1))] (ξ k))
    (hξL : ∀ k < N, MemLp (ξ k) 2 P) (hξc : ∀ k < N, P[ξ k | 𝓕 (τ k)] =ᵐ[P] 0) :
    MemLp (fun ω => ∑ k ∈ range N, H k ω • ξ k ω) 2 P ∧
      ∫ ω, ‖∑ k ∈ range N, H k ω • ξ k ω‖ ^ 2 ∂P ≤
        ∑ k ∈ range N, w k ^ 2 * ∫ ω, ‖ξ k ω‖ ^ 2 ∂P := by
  have hle (k : ℕ) (hk : k < N) : 𝓕 (τ k) ≤ 𝓕 (τ (k + 1)) :=
    h.mono _ _ (hτ k hk).1 (hτ k hk).2.1
  have hHm (k : ℕ) (hk : k < N) : Measurable[𝓕 (τ (k + 1))] (H k) := (hH k hk).mono (hle k hk) le_rfl
  have hMem (k : ℕ) (hk : k < N) : MemLp (fun ω => H k ω • ξ k ω) 2 P := by
    refine (hξL k hk).of_le_mul (c := w k) ?_ (ae_of_all _ fun ω => ?_)
    · exact (((hH k hk).mono (h.le _) le_rfl).aestronglyMeasurable).smul (hξL k hk).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hHw k hk ω) (norm_nonneg _)
  have hcon (k : ℕ) (hk : k < N) : P[fun ω => H k ω • ξ k ω | 𝓕 (τ k)] =ᵐ[P] 0 := by
    have := condExp_smul_of_aestronglyMeasurable_left (μ := P) (m := 𝓕 (τ k))
      (f := H k) (g := ξ k) (hH k hk).aestronglyMeasurable
      ((hMem k hk).integrable one_le_two) ((hξL k hk).integrable one_le_two)
    filter_upwards [this, hξc k hk] with ω h₁ h₂
    refine h₁.trans ?_
    simp [h₂]
  have key := kunita_integral_norm_sum_sq (P := P) (𝓖 := fun k => 𝓕 (τ k)) (N := N)
    (fun k hk => h.le _) hle (f := fun k ω => H k ω • ξ k ω) hMem
    (fun k hk => (((hHm k hk).smul (hξm k hk)).stronglyMeasurable)) hcon
  refine ⟨?_, ?_⟩
  · exact memLp_finsetSum _ fun k hk => hMem k (mem_range.1 hk)
  · rw [key]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) ?_ (ae_of_all _ fun ω => ?_)
    · exact (((memLp_two_iff_integrable_sq_norm (hξL k hk').aestronglyMeasurable).1
        (hξL k hk')).const_mul _)
    · dsimp only
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hHw k hk' ω) 2) (by positivity)

/-- The increment at an adapted point: the data of a martingale difference. -/
private theorem kunita_increment_data (h : IsFlowDriver P 𝓕 s₀ Λ V) (A : ℝ) {u u' : ℝ≥0}
    (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ)
    (hA : ∀ y, Integrable (fun ω => ‖V u' ω y - V u ω y‖ ^ 2) P ∧
      ∫ ω, ‖V u' ω y - V u ω y‖ ^ 2 ∂P ≤ A * ((u' - u : ℝ≥0) : ℝ))
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable[𝓕 u] Z) :
    Measurable[𝓕 u'] (fun ω => V u' ω (Z ω) - V u ω (Z ω)) ∧
      MemLp (fun ω => V u' ω (Z ω) - V u ω (Z ω)) 2 P ∧
      ∫ ω, ‖V u' ω (Z ω) - V u ω (Z ω)‖ ^ 2 ∂P ≤ A * ((u' - u : ℝ≥0) : ℝ) ∧
      P[fun ω => V u' ω (Z ω) - V u ω (Z ω) | 𝓕 u] =ᵐ[P] 0 := by
  have hA' : ∀ y, Integrable (fun ω => ‖V u' ω y - V u ω y‖ ^ 2) P ∧
      ∫ ω, ‖V u' ω y - V u ω y‖ ^ 2 ∂P ≤ A * ((u' - u : ℝ≥0) : ℝ) ^ (((2 : ℕ) : ℝ) / 2) := fun y => by
    simpa using hA y
  obtain ⟨hL, hI⟩ := h.increment_at_adapted (p := 2) two_ne_zero hu huu' hu' hA' hZ
  refine ⟨h.measurable_increment_comp hu huu' hu' (hZ.mono (h.mono u u' hu huu') le_rfl),
    by simpa using hL, by simpa using hI, ?_⟩
  exact h.condExp_increment_at_adapted hu huu' hu' hZ ((by simpa using hL : MemLp _ 2 P).integrable one_le_two)


/-- **Kunita's isometry, two sets of points.** The constant depends only on the driver. -/
theorem IsFlowDriver.exists_integral_norm_sum_increment_sub_sq_le (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {N : ℕ} {τ : ℕ → ℝ≥0},
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      ∀ (H : ℕ → Ω → ℝ) (w : ℕ → ℝ) (Z Z' : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ k < N, Measurable[𝓕 (τ k)] (H k)) → (∀ k < N, ∀ ω, |H k ω| ≤ w k) →
      (∀ k < N, Measurable[𝓕 (τ k)] (Z k)) → (∀ k < N, Measurable[𝓕 (τ k)] (Z' k)) →
      (∀ k < N, Integrable (fun ω => ‖Z k ω - Z' k ω‖ ^ 2) P) →
      MemLp (fun ω => ∑ k ∈ range N, H k ω • ((V (τ (k + 1)) ω (Z k ω) - V (τ k) ω (Z k ω)) -
        (V (τ (k + 1)) ω (Z' k ω) - V (τ k) ω (Z' k ω)))) 2 P ∧
        ∫ ω, ‖∑ k ∈ range N, H k ω • ((V (τ (k + 1)) ω (Z k ω) - V (τ k) ω (Z k ω)) -
          (V (τ (k + 1)) ω (Z' k ω) - V (τ k) ω (Z' k ω)))‖ ^ 2 ∂P ≤
          A * ∑ k ∈ range N, w k ^ 2 * (((τ (k + 1) - τ k : ℝ≥0) : ℝ) *
            ∫ ω, ‖Z k ω - Z' k ω‖ ^ 2 ∂P) := by
  obtain ⟨A, hA0, hA⟩ := h.exists_increment_moments 2
  refine ⟨A, hA0, fun {N τ} hτ H w Z Z' hH hHw hZ hZ' hZZ' => ?_⟩
  have hmom (k : ℕ) (hk : k < N) (y : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun ω => ‖V (τ (k + 1)) ω y - V (τ k) ω y‖ ^ 2) P ∧
      ∫ ω, ‖V (τ (k + 1)) ω y - V (τ k) ω y‖ ^ 2 ∂P ≤ A * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) := by
    have := (hA _ _ (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 y y).1
    simpa using this
  have hmom2 (k : ℕ) (hk : k < N) (x y : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun ω => ‖(V (τ (k + 1)) ω x - V (τ k) ω x) -
        (V (τ (k + 1)) ω y - V (τ k) ω y)‖ ^ 2) P ∧
      ∫ ω, ‖(V (τ (k + 1)) ω x - V (τ k) ω x) - (V (τ (k + 1)) ω y - V (τ k) ω y)‖ ^ 2 ∂P ≤
        A * ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ^ (((2 : ℕ) : ℝ) / 2) * ‖x - y‖ ^ 2 := by
    simpa using (hA _ _ (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 x y).2
  have hd := fun k hk => kunita_increment_data h A (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2
    (hmom k hk) (hZ k hk)
  have hd' := fun k hk => kunita_increment_data h A (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2
    (hmom k hk) (hZ' k hk)
  have hs := fun k hk => h.increment_sub_at_adapted (p := 2) two_ne_zero (hτ k hk).1
    (hτ k hk).2.1 (hτ k hk).2.2 (hmom2 k hk) (hZ k hk) (hZ' k hk) (by simpa using hZZ' k hk)
  obtain ⟨hMem, hbound⟩ := kunita_weighted_sum_le h hτ
    (ξ := fun k ω => (V (τ (k + 1)) ω (Z k ω) - V (τ k) ω (Z k ω)) -
      (V (τ (k + 1)) ω (Z' k ω) - V (τ k) ω (Z' k ω))) hH hHw
    (fun k hk => (hd k hk).1.sub (hd' k hk).1) (fun k hk => by simpa using (hs k hk).1)
    (fun k hk => by
      have h1 := (hd k hk).2.1.integrable one_le_two
      have h2 := (hd' k hk).2.1.integrable one_le_two
      filter_upwards [condExp_sub h1 h2 (𝓕 (τ k)), (hd k hk).2.2.2, (hd' k hk).2.2.2] with
        ω e₁ e₂ e₃
      exact e₁.trans (by simp [e₂, e₃]))
  refine ⟨hMem, hbound.trans ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_range.1 hk
  have := (hs k hk').2.2
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    Real.rpow_one] at this
  calc w k ^ 2 * _ ≤ w k ^ 2 * (A * (((τ (k + 1) - τ k : ℝ≥0) : ℝ) *
        ∫ ω, ‖Z k ω - Z' k ω‖ ^ 2 ∂P)) := by
        refine mul_le_mul_of_nonneg_left (this.trans_eq ?_) (sq_nonneg _)
        ring
    _ = _ := by ring

end MatrixChaos
