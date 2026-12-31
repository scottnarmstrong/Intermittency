module

public import Mathlib.Analysis.Calculus.MeanValue

/-! # The expansion of a composition of near-identity maps

Source: *The intermittent field*, `sections/10-second.tex:79–87` (proof of Theorem 3.15(b)): for
maps `Φ j = id + X j` applied in the order of `List.ofFn` (the convention of
`tendsto_markedMoment_composition`: `foldl (fun F g ↦ g ∘ F) id`, so `Φ 0` first), with the
displacements `X j` small and `C¹` near `x`, the composite displacement is
`∑ j X j x + ∑_{i<j} DX_j(x) X_i(x)` up to an error of second order in the displacements. The
induction on `j` and the mean value theorem on the segments replace the fundamental theorem of
calculus of the paper (no continuity of `DX_j` is needed, only the bounds). -/

public section

open Metric

namespace IntermittentField

private lemma sbexp_foldl_castSucc {E : Type*} {n : ℕ} (Φ : Fin (n + 1) → E → E) :
    (List.ofFn Φ).foldl (fun F g ↦ g ∘ F) id =
      Φ (Fin.last n) ∘ (List.ofFn fun i : Fin n ↦ Φ i.castSucc).foldl (fun F g ↦ g ∘ F) id := by
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]; rfl

private lemma sbexp_sum_lt_succ {G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → G) :
    ∑ j, ∑ i, (if i < j then f j i else 0) =
      ∑ j : Fin n, ∑ i : Fin n, (if i < j then f j.castSucc i.castSucc else 0) +
        ∑ i : Fin n, f (Fin.last n) i.castSucc := by
  have h : ∀ x : Fin n, ¬ Fin.last n < x.castSucc := fun x ↦ not_lt.2 (Fin.le_last _)
  rw [Fin.sum_univ_castSucc]
  simp [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The three first-order estimates of `sbexp_expand`, by induction on the number of maps. -/
private lemma sbexp_aux {x : E} {η : ℝ} (hη : 0 ≤ η) : ∀ (n : ℕ) (Φ X : Fin n → E → E)
    (M A ε : Fin n → ℝ), (∀ j y, Φ j y = y + X j y) → (∀ j, 0 ≤ M j) → (∀ j, 0 ≤ A j) →
    (∀ j, 0 ≤ ε j) → (∀ j, ∀ y ∈ closedBall x η, DifferentiableAt ℝ (X j) y) →
    (∀ j, ∀ y ∈ closedBall x η, ‖X j y‖ ≤ M j) →
    (∀ j, ∀ y ∈ closedBall x η, ‖fderiv ℝ (X j) y‖ ≤ A j) → ∑ j, M j ≤ η →
    (∀ j, ∀ y ∈ closedBall x (∑ i, M i), ‖fderiv ℝ (X j) y - fderiv ℝ (X j) x‖ ≤ ε j) →
    ‖(List.ofFn Φ).foldl (fun F g ↦ g ∘ F) id x - x‖ ≤ ∑ j, M j ∧
    ‖(List.ofFn Φ).foldl (fun F g ↦ g ∘ F) id x - x - ∑ j, X j x‖ ≤ (∑ j, A j) * ∑ j, M j ∧
    ‖(List.ofFn Φ).foldl (fun F g ↦ g ∘ F) id x - x - ∑ j, X j x -
        ∑ j, ∑ i, (if i < j then fderiv ℝ (X j) x (X i x) else 0)‖ ≤
      (∑ j, ε j + ∑ j, ∑ i, (if i < j then A j * A i else 0)) * ∑ j, M j := by
  intro n
  induction n with
  | zero => intro Φ X M A ε _ _ _ _ _ _ _ _ _; simp
  | succ n ih =>
    intro Φ X M A ε hΦ hM0 hA0 hε0 hd hM hA hS hε
    have hSle : ∑ j : Fin n, M j.castSucc ≤ ∑ j, M j := by
      rw [Fin.sum_univ_castSucc]; linarith [hM0 (Fin.last n)]
    obtain ⟨h1, h2, h3⟩ := ih (fun j ↦ Φ j.castSucc) (fun j ↦ X j.castSucc) (fun j ↦ M j.castSucc)
      (fun j ↦ A j.castSucc) (fun j ↦ ε j.castSucc) (fun j ↦ hΦ _) (fun j ↦ hM0 _) (fun j ↦ hA0 _)
      (fun j ↦ hε0 _) (fun j ↦ hd _) (fun j ↦ hM _) (fun j ↦ hA _) (hSle.trans hS)
      (fun j y hy ↦ hε _ y (closedBall_subset_closedBall hSle hy))
    set U := (List.ofFn fun j : Fin n ↦ Φ j.castSucc).foldl (fun F g ↦ g ∘ F) id with hU
    set S := ∑ j : Fin n, M j.castSucc with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hM0 _
    have hSn : ∑ j, M j = S + M (Fin.last n) := Fin.sum_univ_castSucc _
    have hxb : U x ∈ closedBall x S := by rw [mem_closedBall, dist_eq_norm]; exact h1
    have hxη : U x ∈ closedBall x η := closedBall_subset_closedBall (hSle.trans hS) hxb
    have hxx : x ∈ closedBall x η := mem_closedBall_self hη
    rw [sbexp_foldl_castSucc, Function.comp_apply, hΦ]
    set l := Fin.last n
    set u := ‖U x - x‖ with hu
    have hlip : ‖X l (U x) - X l x‖ ≤ A l * u :=
      (convex_closedBall x η).norm_image_sub_le_of_norm_fderiv_le (hd l) (hA l) hxx hxη
    have hbd : ‖X l (U x) - X l x - fderiv ℝ (X l) x (U x - x)‖ ≤ ε l * u := by
      have hmem : ∀ y ∈ closedBall x S, y ∈ closedBall x η := fun y hy ↦
        closedBall_subset_closedBall (hSle.trans hS) hy
      have := (convex_closedBall x S).norm_image_sub_le_of_norm_fderiv_le
        (f := fun y ↦ X l y - fderiv ℝ (X l) x y) (C := ε l)
        (fun y hy ↦ (hd l y (hmem y hy)).sub (fderiv ℝ (X l) x).differentiableAt)
        (fun y hy ↦ by
          rw [fderiv_fun_sub (hd l y (hmem y hy)) (fderiv ℝ (X l) x).differentiableAt,
            ContinuousLinearMap.fderiv]
          exact hε l y (closedBall_subset_closedBall hSle hy))
        (mem_closedBall_self hS0) hxb
      have e : X l (U x) - X l x - fderiv ℝ (X l) x (U x - x) =
          X l (U x) - fderiv ℝ (X l) x (U x) - (X l x - fderiv ℝ (X l) x x) := by
        rw [map_sub]; abel
      rw [e]; exact this
    have hAx : ‖fderiv ℝ (X l) x‖ ≤ A l := hA l x hxx
    have hMl : ‖X l (U x)‖ ≤ M l := hM l _ hxη
    have hApos : 0 ≤ ∑ j : Fin n, A j.castSucc := Finset.sum_nonneg fun j _ ↦ hA0 _
    have hA2 : ∑ j : Fin (n + 1), A j = ∑ j : Fin n, A j.castSucc + A l := Fin.sum_univ_castSucc _
    have hε2 : ∑ j : Fin (n + 1), ε j = ∑ j : Fin n, ε j.castSucc + ε l := Fin.sum_univ_castSucc _
    have hX2 : ∑ j : Fin (n + 1), X j x = ∑ j : Fin n, X j.castSucc x + X l x :=
      Fin.sum_univ_castSucc _
    have hAA := sbexp_sum_lt_succ (fun j i : Fin (n + 1) ↦ A j * A i)
    have hXX := sbexp_sum_lt_succ (fun j i : Fin (n + 1) ↦ fderiv ℝ (X j) x (X i x))
    have hD : ∑ i : Fin n, fderiv ℝ (X l) x (X i.castSucc x) =
        fderiv ℝ (X l) x (∑ i : Fin n, X i.castSucc x) := (map_sum _ _ _).symm
    refine ⟨?_, ?_, ?_⟩
    · calc ‖U x + X l (U x) - x‖ = ‖(U x - x) + X l (U x)‖ := by congr 1; abel
        _ ≤ u + M l := (norm_add_le _ _).trans (by gcongr)
        _ ≤ _ := by rw [hSn]; gcongr
    · have : U x + X l (U x) - x - ∑ j, X j x =
          (U x - x - ∑ j : Fin n, X j.castSucc x) + (X l (U x) - X l x) := by rw [hX2]; abel
      rw [this, hA2, hSn]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (∑ j : Fin n, A j.castSucc) * S + A l * S := add_le_add h2 (hlip.trans (mul_le_mul_of_nonneg_left h1 (hA0 l)))
        _ ≤ _ := by nlinarith [hM0 l, hA0 l]
    · have : U x + X l (U x) - x - ∑ j, X j x -
          ∑ j, ∑ i, (if i < j then fderiv ℝ (X j) x (X i x) else 0) =
          (U x - x - ∑ j : Fin n, X j.castSucc x - ∑ j : Fin n, ∑ i : Fin n,
            (if i < j then fderiv ℝ (X j.castSucc) x (X i.castSucc x) else 0)) +
          (X l (U x) - X l x - fderiv ℝ (X l) x (U x - x)) +
          fderiv ℝ (X l) x (U x - x - ∑ i : Fin n, X i.castSucc x) := by
        rw [hXX, hX2, hD]; simp only [map_sub]; abel
      rw [this, hε2, hSn]
      have hAA' : ∑ j, ∑ i, (if i < j then A j * A i else 0) =
          ∑ j : Fin n, ∑ i : Fin n, (if i < j then A j.castSucc * A i.castSucc else 0) +
            A l * ∑ i : Fin n, A i.castSucc := by
        rw [hAA, Finset.mul_sum]
      rw [hAA']
      have hc : 0 ≤ ∑ j : Fin n, ε j.castSucc + ∑ j : Fin n, ∑ i : Fin n,
          (if i < j then A j.castSucc * A i.castSucc else 0) :=
        add_nonneg (Finset.sum_nonneg fun j _ ↦ hε0 _) (Finset.sum_nonneg fun j _ ↦
          Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact mul_nonneg (hA0 _) (hA0 _); exact le_rfl])
      have h4 : ‖fderiv ℝ (X l) x (U x - x - ∑ i : Fin n, X i.castSucc x)‖ ≤
          A l * ((∑ j : Fin n, A j.castSucc) * S) :=
        ((fderiv ℝ (X l) x).le_opNorm _).trans ((mul_le_mul hAx h2 (norm_nonneg _) (hA0 l)))
      calc _ ≤ ‖_‖ + ‖_‖ + ‖_‖ := (norm_add₃_le)
        _ ≤ (∑ j : Fin n, ε j.castSucc + ∑ j : Fin n, ∑ i : Fin n,
              (if i < j then A j.castSucc * A i.castSucc else 0)) * S + ε l * S +
            A l * ((∑ j : Fin n, A j.castSucc) * S) :=
          add_le_add (add_le_add h3 (hbd.trans (mul_le_mul_of_nonneg_left h1 (hε0 l)))) h4
        _ ≤ _ := by nlinarith [hM0 l, mul_nonneg hApos (hM0 l), mul_nonneg (hA0 l) hApos, hε0 l, mul_nonneg hc (hM0 l), mul_nonneg (hε0 l) (hM0 l), mul_nonneg (mul_nonneg (hA0 l) hApos) (hM0 l)]

/-- **Expansion of a composition** (10:79–87). Let `Φ j = id + X j` (`j : Fin n`), applied in the
order of `List.ofFn` (`Φ 0` first, the convention). At `x`, on the closed `η`-ball let `X j` be
differentiable with `‖X j‖ ≤ M j` and `‖D(X j)‖ ≤ A j`, with `∑ M ≤ η`, and let `ε j` bound the
oscillation `‖D(X j) y - D(X j) x‖` of `D(X j)` on the ball of radius `S = ∑ M` around `x`. Then
`U x = x + ∑ j X j x + ∑_{i<j} D(X j)(x) (X i x)` with an error at most `(∑ ε + (∑ A)²) S`. -/
theorem sbexp_expand {n : ℕ} {Φ X : Fin n → E → E} (hΦ : ∀ j y, Φ j y = y + X j y)
    {x : E} {η : ℝ} (hη : 0 ≤ η) {M A ε : Fin n → ℝ}
    (hd : ∀ j, ∀ y ∈ closedBall x η, DifferentiableAt ℝ (X j) y)
    (hM : ∀ j, ∀ y ∈ closedBall x η, ‖X j y‖ ≤ M j)
    (hA : ∀ j, ∀ y ∈ closedBall x η, ‖fderiv ℝ (X j) y‖ ≤ A j) (hS : ∑ j, M j ≤ η)
    (hε : ∀ j, ∀ y ∈ closedBall x (∑ i, M i), ‖fderiv ℝ (X j) y - fderiv ℝ (X j) x‖ ≤ ε j) :
    ‖(List.ofFn Φ).foldl (fun F g ↦ g ∘ F) id x - x - ∑ j, X j x -
        ∑ j, ∑ i, (if i < j then fderiv ℝ (X j) x (X i x) else 0)‖ ≤
      (∑ j, ε j) * ∑ j, M j + (∑ j, A j) ^ 2 * ∑ j, M j := by
  have hxx : x ∈ closedBall x η := mem_closedBall_self hη
  have hM0 : ∀ j, 0 ≤ M j := fun j ↦ (norm_nonneg _).trans (hM j x hxx)
  have hA0 : ∀ j, 0 ≤ A j := fun j ↦ (norm_nonneg _).trans (hA j x hxx)
  have hε0 : ∀ j, 0 ≤ ε j := fun j ↦ (norm_nonneg _).trans
    (hε j x (mem_closedBall_self (Finset.sum_nonneg fun i _ ↦ hM0 i)))
  have h := (sbexp_aux hη n Φ X M A ε hΦ hM0 hA0 hε0 hd hM hA hS hε).2.2
  have hsq : ∑ j, ∑ i, (if i < j then A j * A i else 0) ≤ (∑ j, A j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hA0 _) (hA0 _)
  refine h.trans ?_
  rw [add_mul]
  gcongr
  exact Finset.sum_nonneg fun j _ ↦ hM0 j

