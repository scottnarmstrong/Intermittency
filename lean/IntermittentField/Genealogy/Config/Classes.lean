module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! # Ending and continuing marks, and the classes (Step 2 of Lemma 9.2, 06:68)

Abstract scale data `l N i j` (the pair scales), the smallest near scale `lm N = l_-`, the largest scale
`lp N = l_+`, attained at the pair `(ip, jp)`, and `near i j` (the pairs with `(l_+ - l_ij)/h` bounded),
as produced by `gnsplit_config`. The mark `i` is *ending* if `near i i` (`n_i ≥ l_-`, eventually) and
*continuing* otherwise; continuing `i, j` are equivalent, `i ∼ j`, if `¬ near i j` (`l_ij < l_-`,
eventually). By `gnsplit_near_of_ending` the relation `¬ near i j` holds only between continuing marks,
so it is an equivalence relation on the continuing marks (`gnsplit_near_symm`, `gnsplit_not_near_trans`);
no class is everything (`gnsplit_exists_near`). -/

public section

open Filter

namespace IntermittentField

variable {k : ℕ} {l : ℕ → Fin k → Fin k → ℤ} {lm lp : ℕ → ℤ} {near : Fin k → Fin k → Prop}
  {h : ℕ → ℝ}

/-- `near` is symmetric, when the scales are. -/
theorem gnsplit_near_symm (hsymm : ∀ N i j, l N i j = l N j i)
    (hnear : ∀ᶠ N in atTop, ∀ i j, near i j ↔ lm N ≤ l N i j) {i j : Fin k} :
    near i j ↔ near j i := by
  obtain ⟨N, hN⟩ := hnear.exists
  rw [hN i j, hN j i, hsymm]

/-- An ending mark is near every mark (`l_ij ≥ n_i ≥ l_-`). -/
theorem gnsplit_near_of_ending
    (hpair : ∀ N i j, l N i i ≤ l N i j)
    (hnear : ∀ᶠ N in atTop, ∀ i j, near i j ↔ lm N ≤ l N i j) {i : Fin k} (hi : near i i)
    (j : Fin k) : near i j := by
  obtain ⟨N, hN⟩ := hnear.exists
  exact (hN i j).2 (((hN i i).1 hi).trans (hpair N i j))

/-- Transitivity of `∼`: `l_ij' ≤ max {l_ij, l_jj'} + 1` and `l_ij, l_jj' ≤ l_- - 2h`. -/
theorem gnsplit_not_near_trans (hh : ∀ N, 1 ≤ h N)
    (hpair : ∀ N i j j', l N i j' ≤ max (l N i j) (l N j j') + 1)
    (hnear : ∀ᶠ N in atTop, ∀ i j, near i j ↔ lm N ≤ l N i j)
    (hfar : ∀ B : ℝ, ∀ᶠ N in atTop, ∀ i j, ¬ near i j → ((l N i j : ℤ) : ℝ) ≤ lm N - B * h N)
    {i j j' : Fin k} (h1 : ¬ near i j) (h2 : ¬ near j j') : ¬ near i j' := by
  obtain ⟨N, hN, h3, h4⟩ : ∃ N, (∀ i j, near i j ↔ lm N ≤ l N i j) ∧
      ((l N i j : ℤ) : ℝ) ≤ lm N - 2 * h N ∧ ((l N j j' : ℤ) : ℝ) ≤ lm N - 2 * h N := by
    obtain ⟨N, a, b, c⟩ := (hnear.and ((hfar 2).and (hfar 2))).exists
    exact ⟨N, a, b i j h1, c j j' h2⟩
  rw [hN]
  intro hle
  have h5 := hpair N i j j'
  have h6 := hh N
  rcases max_cases (l N i j) (l N j j') with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h5 <;>
    · have h7 := (Int.cast_le (R := ℝ)).2 h5
      have : (lm N : ℝ) ≤ l N i j' := by exact_mod_cast hle
      push_cast at h7
      linarith

/-- No class is everything: every mark is near some mark. This uses the pair `(ip, jp)` where the
largest scale `l_+` is attained. -/
theorem gnsplit_exists_near (hh : ∀ N, 1 ≤ h N) (hsymm : ∀ N i j, l N i j = l N j i)
    (hpair : ∀ N i j j', l N i j' ≤ max (l N i j) (l N j j') + 1)
    (hnear : ∀ᶠ N in atTop, ∀ i j, near i j ↔ lm N ≤ l N i j)
    (hfar : ∀ B : ℝ, ∀ᶠ N in atTop, ∀ i j, ¬ near i j → ((l N i j : ℤ) : ℝ) ≤ lm N - B * h N)
    (hlm : ∀ N, lm N ≤ lp N) {ip jp : Fin k} (hp : ∀ N, l N ip jp = lp N) (i : Fin k) :
    ∃ j, near i j := by
  by_contra hcon
  push Not at hcon
  have hpp : near ip jp := by
    obtain ⟨N, hN⟩ := hnear.exists
    exact (hN ip jp).2 (hp N ▸ hlm N)
  have hs := fun a b ↦ gnsplit_near_symm (near := near) hsymm hnear (i := a) (j := b)
  exact gnsplit_not_near_trans hh hpair hnear hfar (j := i) (fun hj ↦ hcon jp ((hs _ _).1 hj))
    (hcon ip) (hs _ _ |>.2 hpp)

end IntermittentField
