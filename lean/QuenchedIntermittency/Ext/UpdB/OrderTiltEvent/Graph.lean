module

public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Locality
public import QuenchedIntermittency.Separation.Background.Errors.Read
import AnomalousScaling.Exports.ABKCellP3
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.VariableMoments

/-! # The dependency graph of the event of the local lemma

Section 11, Step 6c, the dependency graph (`12-order.tex:303–304`), centred at `0`. The vertices are the
scales `i`, whose variable `Y_i` reads the shell `k` on `qibRead d i k`, and the blocks `(b_j, l_j]`, whose
event reads these shells on the closed cube `□_{l_j}`. Two scales are far if `|i - i'| ≥ r + 3`; a scale `i`
and a block are far if `i ≤ b_j + N` or `i ≥ l_j + D_* + r + 3`; two blocks are always far. Under the tilted
law, a vertex is independent of any set of vertices far from it.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.OrderTilt QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} {κ : Type*}

/-- The set on which the vertex `v` observes the shell `k`: `qibRead d i k` for a scale `i`, and the
closed cube of side `3^{l_j}`, for `b_j < k ≤ l_j`, for a block `j`. -/
@[expose] def vertexRead (d : ℕ) (b l : κ → ℤ) : ℤ ⊕ κ → ℤ → Set (Vec d)
  | .inl i, k => qibRead d i k
  | .inr j, k => {x | b j < k ∧ k ≤ l j ∧ ‖x‖ ≤ 3 ^ l j / 2}

/-- Two vertices which are not joined in the dependency graph. -/
@[expose] def VertexFar (d r : ℕ) (b l : κ → ℤ) : ℤ ⊕ κ → ℤ ⊕ κ → Prop
  | .inl i, .inl i' => (r : ℤ) + 3 ≤ |i - i'|
  | .inl i, .inr j => i ≤ b j + qibN d ∨ l j + qibDs d + r + 3 ≤ i
  | .inr j, .inl i => i ≤ b j + qibN d ∨ l j + qibDs d + r + 3 ≤ i
  | .inr j, .inr j' => j ≠ j'

theorem measurableSet_vertexRead (b l : κ → ℤ) (v : ℤ ⊕ κ) (k : ℤ) :
    MeasurableSet (vertexRead d b l v k) := by
  rcases v with i | j
  · exact qibRead_measurable i k
  · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_le measurable_norm measurable_const))

private theorem half_pow_le {l i : ℤ} (h : l ≤ i - 2) {y : Vec d} (hy : ‖y‖ ≤ 3 ^ l / 2) :
    ‖y‖ ≤ 3 ^ (i - 2) :=
  (hy.trans (half_le_self (by positivity))).trans (zpow_le_zpow_right₀ (by norm_num) h)

private theorem far_symm {A B : Set (Vec d)} {c : ℝ} (h : ∀ x ∈ A, ∀ y ∈ B, c ≤ vecNorm (x - y)) :
    ∀ x ∈ B, ∀ y ∈ A, c ≤ vecNorm (x - y) := fun x hx y hy ↦ by
  have h1 := Algsuperdiff.Section5.Support.vecNorm_smul (-1) (y - x)
  rw [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] at h1
  exact (h y hy x hx).trans_eq h1.symm

private theorem scale_block_far {b l i k : ℤ} {r : ℕ}
    (h : i ≤ b + qibN d ∨ l + qibDs d + r + 3 ≤ i) {x : Vec d} (hx : x ∈ qibRead d i k)
    (hb : b < k) (hl : k ≤ l) : x ∈ qibAnn d i ∧ k ≤ i - qibN d ∧ k ≤ i - r - 2 ∧ l ≤ i - 2 := by
  have hD : qibDs d = qibN d + 2 := rfl
  rcases hx with ⟨hk, hx⟩ | ⟨hk, -⟩ <;> simp only [Set.mem_ofPred_eq] at hk
  · exact ⟨hx, hk, by lia, by lia⟩
  · lia

variable [NeZero d]

/-- Vertices which are far observe every shell `k` at distance `√d 3^k`. -/
theorem vertexRead_far {r : ℕ} {b l : κ → ℤ}
    (hbl : Pairwise fun j j' ↦ l j ≤ b j' ∨ l j' ≤ b j) {u v : ℤ ⊕ κ} (h : VertexFar d r b l u v)
    (k : ℤ) : ∀ x ∈ vertexRead d b l u k, ∀ y ∈ vertexRead d b l v k,
      Real.sqrt d * 3 ^ k ≤ vecNorm (x - y) := by
  have hN : ∀ x y : Vec d, ‖x - y‖ ≤ vecNorm (x - y) := fun x y ↦ ShellField.norm_vec_le_vecNorm _
  have hsb (i : ℤ) (j : κ) (h : i ≤ b j + qibN d ∨ l j + qibDs d + r + 3 ≤ i) :
      ∀ x ∈ vertexRead d b l (.inl i) k, ∀ y ∈ vertexRead d b l (.inr j) k,
        Real.sqrt d * 3 ^ k ≤ vecNorm (x - y) := fun x hx y hy ↦ by
    obtain ⟨h1, h2, -, h3⟩ := scale_block_far h hx hy.1 hy.2.1
    exact qibAnn_far h2 h1 (half_pow_le h3 hy.2.2)
  rcases u with i | j <;> rcases v with i' | j'
  · intro x hx y hy
    have h1 : (r : ℤ) + 3 ≤ |i - i'| := h
    rcases le_abs.1 h1 with h2 | h2
    · have h3 := qibRead_sep (show i' + 3 ≤ i by lia) hy hx
      rw [norm_sub_rev] at h3
      exact h3.trans (hN x y)
    · exact (qibRead_sep (show i + 3 ≤ i' by lia) hx hy).trans (hN x y)
  · exact hsb i j' h
  · exact far_symm (hsb i' j h)
  · intro x hx y hy
    have h1 := hbl h
    have h2 := hx.1
    have h3 := hx.2.1
    have h4 := hy.1
    have h5 := hy.2.1
    lia

/-- For every shell `k`, either the vertex `v` or all vertices far from `v` observe the shell at
distance `√d 3^k` from the ball of the tilt. -/
theorem vertexRead_far_ball {r : ℕ} {b l : κ → ℤ}
    (hbl : Pairwise fun j j' ↦ l j ≤ b j' ∨ l j' ≤ b j) (v : ℤ ⊕ κ) (k : ℤ) :
    (∀ x ∈ vertexRead d b l v k, ∀ y ∈ euclideanBall (0 : Vec d) ((3 : ℝ) ^ (k + r)),
      Real.sqrt d * 3 ^ k ≤ vecNorm (x - y)) ∨
    ∀ u, VertexFar d r b l v u → ∀ x ∈ vertexRead d b l u k,
      ∀ y ∈ euclideanBall (0 : Vec d) ((3 : ℝ) ^ (k + r)),
        Real.sqrt d * 3 ^ k ≤ vecNorm (x - y) := by
  have hD : qibDs d = qibN d + 2 := rfl
  rcases v with i | j
  · by_cases hk : k = i - qibDs d ∨ (i - r - 2 < k ∧ k ≤ i - qibN d)
    · right
      rintro (i' | j) h x hx y hy
      · have h1 : (r : ℤ) + 3 ≤ |i - i'| := h
        have h2 := le_abs.1 h1
        rcases hx with ⟨hk', hx⟩ | ⟨hk', -⟩ <;> simp only [Set.mem_ofPred_eq] at hk'
        · exact qibAnn_far_ball (by lia) hk' hx hy
        · lia
      · have h1 : i ≤ b j + qibN d ∨ l j + qibDs d + r + 3 ≤ i := h
        have h2 := hx.1
        have h3 := hx.2.1
        lia
    · left
      intro x hx y hy
      rcases hx with ⟨hk', hx⟩ | ⟨hk', -⟩ <;> simp only [Set.mem_ofPred_eq] at hk'
      · exact qibAnn_far_ball (by lia) hk' hx hy
      · exact absurd (Or.inl hk') hk
  · by_cases hk : b j < k ∧ k ≤ l j
    · right
      rintro (i | j') h x hx y hy
      · obtain ⟨h1, h2, h3, -⟩ := scale_block_far h hx hk.1 hk.2
        exact qibAnn_far_ball h3 h2 h1 hy
      · have h1 := hbl (show j ≠ j' from h)
        have h2 := hx.1
        have h3 := hx.2.1
        lia
    · left
      intro x hx
      exact absurd ⟨hx.1, hx.2.1⟩ hk

/-- **The dependency graph**: under the tilted law a vertex is independent of the `σ`-algebra
generated by any set of vertices far from it. -/
theorem indep_vertexRead_shellTilt [Countable κ] (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d)
    {γ : ℝ} (hM : IsShellModel M γ cstar) (r : ℕ) (I : Finset ℤ) (K : ℝ) {b l : κ → ℤ}
    (hbl : Pairwise fun j j' ↦ l j ≤ b j' ∨ l j' ≤ b j) (v : ℤ ⊕ κ) (S : Set (ℤ ⊕ κ))
    (hS : ∀ u ∈ S, VertexFar d r b l v u) :
    Indep (completion M.P.toMeasure (shellObs (vertexRead d b l v)))
      (completion M.P.toMeasure (shellObs fun k ↦ ⋃ u ∈ S, vertexRead d b l u k))
      (shellTilt M cstar r 0 I K) := by
  refine indep_shellObs_shellTilt cstar hcstar M hM r 0 I K (measurableSet_vertexRead b l v)
    (fun k ↦ .biUnion S.to_countable fun u _ ↦ measurableSet_vertexRead b l u k)
    (fun k x hx y hy ↦ ?_) fun k _ ↦ ?_
  · obtain ⟨u, hu, hy⟩ := Set.mem_iUnion₂.1 hy
    exact vertexRead_far hbl (hS u hu) k x hx y hy
  · refine (vertexRead_far_ball hbl v k).imp id fun h x hx y hy ↦ ?_
    obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.1 hx
    exact h u (hS u hu) x hx y hy

end QuenchedIntermittency.OrderTiltEvent
