module

public import IntermittentField.Second.Expand.Comp

/-! # The sign cancellation in `δU`

Source: *The intermittent field*, `sections/10-second.tex:86` ("In `δU` the displacements `X_j`
cancel, since each depends on at most one of `s₀` and `s₁`, and so do the terms of the pairs, except
that of the two marked maps"). `sbexpDelta F = ¼(F⁺⁺ - F⁺⁻ - F⁻⁺ + F⁻⁻)` is the operator `δ` of
`tendsto_markedMoment_composition` (`true` is the sign `+`). -/

public section

open Metric

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sign difference `δF = ¼(F⁺⁺ - F⁺⁻ - F⁻⁺ + F⁻⁻)` (`true` is `+`), as in
`tendsto_markedMoment_composition`. -/
@[expose] noncomputable def sbexpDelta {G : Type*} [AddCommGroup G] [Module ℝ G] (F : Bool → Bool → G) : G :=
  (1 / 4 : ℝ) • (F true true - F true false - F false true + F false false)

private lemma sbexpDelta_sum {G : Type*} [AddCommGroup G] [Module ℝ G] {ι : Type*}
    (t : Finset ι) (F : ι → Bool → Bool → G) :
    sbexpDelta (fun s₀ s₁ ↦ ∑ k ∈ t, F k s₀ s₁) = ∑ k ∈ t, sbexpDelta (F k) := by
  simp only [sbexpDelta, ← Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

private lemma sbexpDelta_sub {G : Type*} [AddCommGroup G] [Module ℝ G] (F F' : Bool → Bool → G) :
    sbexpDelta (fun s₀ s₁ ↦ F s₀ s₁ - F' s₀ s₁) = sbexpDelta F - sbexpDelta F' := by
  simp only [sbexpDelta, ← smul_sub]; congr 1; abel

private lemma sbexpDelta_eq_zero_left {G : Type*} [AddCommGroup G] [Module ℝ G] {F : Bool → Bool → G}
    (h : ∀ s₀ s₀' s₁, F s₀ s₁ = F s₀' s₁) : sbexpDelta F = 0 := by
  have : F true true - F true false - F false true + F false false = 0 := by
    rw [h false true true, h false true false]; abel
  simp [sbexpDelta, this]

private lemma sbexpDelta_eq_zero_right {G : Type*} [AddCommGroup G] [Module ℝ G] {F : Bool → Bool → G}
    (h : ∀ s₀ s₁ s₁', F s₀ s₁ = F s₀ s₁') : sbexpDelta F = 0 := by
  have : F true true - F true false - F false true + F false false = 0 := by
    rw [h true false true, h false false true]; abel
  simp [sbexpDelta, this]

private lemma sbexpDelta_add {G : Type*} [AddCommGroup G] [Module ℝ G] (F F' : Bool → Bool → G) :
    sbexpDelta (fun s₀ s₁ ↦ F s₀ s₁ + F' s₀ s₁) = sbexpDelta F + sbexpDelta F' := by
  simp only [sbexpDelta, ← smul_add]; congr 1; abel

/-- The pairs `(j, i)`, `i < j`, other than `(a, b)` cancel in `δ`, for `{a, b} = {j₀, j₁}`. -/
private lemma sbexp_delta_pairs {n : ℕ} (X : Bool → Bool → Fin n → E → E) {j₀ j₁ a b : Fin n}
    (hj : j₀ ≠ j₁) (hab : b < a) (hc : (a = j₀ ∧ b = j₁) ∨ (a = j₁ ∧ b = j₀))
    (h0 : ∀ j, j ≠ j₀ → ∀ s₀ s₀' s₁, X s₀ s₁ j = X s₀' s₁ j)
    (h1 : ∀ j, j ≠ j₁ → ∀ s₀ s₁ s₁', X s₀ s₁ j = X s₀ s₁' j) (x : E) :
    sbexpDelta (fun s₀ s₁ ↦
        ∑ j, ∑ i, (if i < j then fderiv ℝ (X s₀ s₁ j) x (X s₀ s₁ i x) else 0)) =
      sbexpDelta (fun s₀ s₁ ↦ fderiv ℝ (X s₀ s₁ a) x (X s₀ s₁ b x)) := by
  have hk : ∀ j i, i < j → ¬ (j = a ∧ i = b) →
      sbexpDelta (fun s₀ s₁ ↦ fderiv ℝ (X s₀ s₁ j) x (X s₀ s₁ i x)) = 0 := by
    intro j i hij hne
    by_cases hj0 : j ≠ j₀ ∧ i ≠ j₀
    · exact sbexpDelta_eq_zero_left fun s₀ s₀' s₁ ↦ by
        rw [h0 j hj0.1 s₀ s₀' s₁, h0 i hj0.2 s₀ s₀' s₁]
    by_cases hj1 : j ≠ j₁ ∧ i ≠ j₁
    · exact sbexpDelta_eq_zero_right fun s₀ s₁ s₁' ↦ by
        rw [h1 j hj1.1 s₀ s₁ s₁', h1 i hj1.2 s₀ s₁ s₁']
    exfalso
    simp only [not_and_or, not_not] at hj0 hj1
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj0 with rfl | rfl <;>
      rcases hj1 with h | h <;> simp_all [lt_asymm]
  have hk' : ∀ j i, sbexpDelta (fun s₀ s₁ ↦
      if i < j then fderiv ℝ (X s₀ s₁ j) x (X s₀ s₁ i x) else 0) =
      if j = a ∧ i = b then sbexpDelta (fun s₀ s₁ ↦ fderiv ℝ (X s₀ s₁ a) x (X s₀ s₁ b x)) else 0 := by
    intro j i
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      by_cases hne : j = a ∧ i = b
      · obtain ⟨rfl, rfl⟩ := hne; simp
      · simp only [hne, ↓reduceIte]; exact hk j i hij hne
    · have : ¬ (j = a ∧ i = b) := fun h ↦ hij (h.1 ▸ h.2 ▸ hab)
      simp [hij, this, sbexpDelta]
  refine (sbexpDelta_sum _ _).trans ?_
  simp_rw [fun j ↦ sbexpDelta_sum Finset.univ (fun i s₀ s₁ ↦
    (if i < j then fderiv ℝ (X s₀ s₁ j) x (X s₀ s₁ i x) else 0)), hk']
  simp [ite_and]

/-- **The sign cancellation** (10:86). Let `X s₀ s₁ j` depend on `s₀` only for `j = j₀` and on `s₁`
only for `j = j₁` (`j₀ ≠ j₁`). Then in `δ` of the second-order expansion of the composite
displacement the single displacements and all pairs but `{j₀, j₁}` cancel exactly: what remains is
the pair term `D(X j_max)(x) (X j_min x)` (the later map linearised at the earlier displacement). -/
theorem sbexp_delta {n : ℕ} (X : Bool → Bool → Fin n → E → E) {j₀ j₁ : Fin n} (hj : j₀ ≠ j₁)
    (h0 : ∀ j, j ≠ j₀ → ∀ s₀ s₀' s₁, X s₀ s₁ j = X s₀' s₁ j)
    (h1 : ∀ j, j ≠ j₁ → ∀ s₀ s₁ s₁', X s₀ s₁ j = X s₀ s₁' j) (x : E) :
    sbexpDelta (fun s₀ s₁ ↦ ∑ j, X s₀ s₁ j x +
        ∑ j, ∑ i, (if i < j then fderiv ℝ (X s₀ s₁ j) x (X s₀ s₁ i x) else 0)) =
      sbexpDelta (fun s₀ s₁ ↦ if j₁ < j₀ then fderiv ℝ (X s₀ s₁ j₀) x (X s₀ s₁ j₁ x)
        else fderiv ℝ (X s₀ s₁ j₁) x (X s₀ s₁ j₀ x)) := by
  have hL : sbexpDelta (fun s₀ s₁ ↦ ∑ j, X s₀ s₁ j x) = 0 := by
    refine (sbexpDelta_sum _ (fun j s₀ s₁ ↦ X s₀ s₁ j x)).trans (Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hj0 : j = j₀
    · exact sbexpDelta_eq_zero_right fun s₀ s₁ s₁' ↦ by
        rw [h1 j (hj0 ▸ hj) s₀ s₁ s₁']
    · exact sbexpDelta_eq_zero_left fun s₀ s₀' s₁ ↦ by rw [h0 j hj0 s₀ s₀' s₁]
  rw [sbexpDelta_add, hL, zero_add]
  by_cases h : j₁ < j₀
  · simp only [h, ↓reduceIte]
    exact sbexp_delta_pairs X hj h (Or.inl ⟨rfl, rfl⟩) h0 h1 x
  · simp only [h, ↓reduceIte]
    exact sbexp_delta_pairs X hj (lt_of_le_of_ne (not_lt.1 h) hj) (Or.inr ⟨rfl, rfl⟩) h0 h1 x

private lemma sbexpDelta_norm_le {F : Bool → Bool → E} {B : ℝ} (h : ∀ s₀ s₁, ‖F s₀ s₁‖ ≤ B) :
    ‖sbexpDelta F‖ ≤ B := by
  have h1 := norm_sub_le (F true true - F true false - F false true) (-F false false)
  have h2 := norm_sub_le (F true true - F true false) (F false true)
  have h3 := norm_sub_le (F true true) (F true false)
  have : ‖F true true - F true false - F false true + F false false‖ ≤ 4 * B := by
    rw [← sub_neg_eq_add]
    have := h true true; have := h true false; have := h false true; have := h false false
    rw [norm_neg] at h1; linarith
  rw [sbexpDelta, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

/-- **`δU` at second order** (10:79–87 together): `Φ s₀ s₁ j = id + X s₀ s₁ j` with `X s₀ s₁ j`
depending on `s₀` only for `j = j₀` and on `s₁` only for `j = j₁` (`j₀ ≠ j₁`), the bounds of
`sbexp_expand` holding for all four sign choices with common `M A ε`. Then `δ` of the composite
at `x` differs from `δ` of the marked pair term `D(X j_max)(x) (X j_min x)` by at most
`(∑ ε + (∑ A)²) ∑ M`. -/
theorem sbexp_delta_comp {n : ℕ} {Φ X : Bool → Bool → Fin n → E → E} {j₀ j₁ : Fin n}
    (hj : j₀ ≠ j₁) (h0 : ∀ j, j ≠ j₀ → ∀ s₀ s₀' s₁, X s₀ s₁ j = X s₀' s₁ j)
    (h1 : ∀ j, j ≠ j₁ → ∀ s₀ s₁ s₁', X s₀ s₁ j = X s₀ s₁' j)
    (hΦ : ∀ s₀ s₁ j y, Φ s₀ s₁ j y = y + X s₀ s₁ j y) {x : E} {η : ℝ} (hη : 0 ≤ η)
    {M A ε : Fin n → ℝ}
    (hd : ∀ s₀ s₁ j, ∀ y ∈ closedBall x η, DifferentiableAt ℝ (X s₀ s₁ j) y)
    (hM : ∀ s₀ s₁ j, ∀ y ∈ closedBall x η, ‖X s₀ s₁ j y‖ ≤ M j)
    (hA : ∀ s₀ s₁ j, ∀ y ∈ closedBall x η, ‖fderiv ℝ (X s₀ s₁ j) y‖ ≤ A j) (hS : ∑ j, M j ≤ η)
    (hε : ∀ s₀ s₁ j, ∀ y ∈ closedBall x (∑ i, M i),
      ‖fderiv ℝ (X s₀ s₁ j) y - fderiv ℝ (X s₀ s₁ j) x‖ ≤ ε j) :
    ‖sbexpDelta (fun s₀ s₁ ↦ (List.ofFn (Φ s₀ s₁)).foldl (fun F g ↦ g ∘ F) id x) -
        sbexpDelta (fun s₀ s₁ ↦ if j₁ < j₀ then fderiv ℝ (X s₀ s₁ j₀) x (X s₀ s₁ j₁ x)
          else fderiv ℝ (X s₀ s₁ j₁) x (X s₀ s₁ j₀ x))‖ ≤
      (∑ j, ε j) * ∑ j, M j + (∑ j, A j) ^ 2 * ∑ j, M j := by
  rw [← sbexp_delta X hj h0 h1 x, ← sbexpDelta_sub]
  have hc : sbexpDelta (fun _ _ : Bool ↦ x) = 0 := sbexpDelta_eq_zero_left fun _ _ _ ↦ rfl
  have : ∀ s₀ s₁ : Bool, (List.ofFn (Φ s₀ s₁)).foldl (fun F g ↦ g ∘ F) id x -
      (∑ j, X s₀ s₁ j x + ∑ j, ∑ i, (if i < j then fderiv ℝ (X s₀ s₁ j) x (X s₀ s₁ i x) else 0)) =
      ((List.ofFn (Φ s₀ s₁)).foldl (fun F g ↦ g ∘ F) id x - x - ∑ j, X s₀ s₁ j x -
        ∑ j, ∑ i, (if i < j then fderiv ℝ (X s₀ s₁ j) x (X s₀ s₁ i x) else 0)) + x := by
    intro s₀ s₁; abel
  simp only [this]
  rw [sbexpDelta_add, hc, add_zero]
  exact sbexpDelta_norm_le fun s₀ s₁ ↦
    sbexp_expand (hΦ s₀ s₁) hη (hd s₀ s₁) (hM s₀ s₁) (hA s₀ s₁) hS (hε s₀ s₁)
