module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chains of cells near a surface

Source: `sections/07-levels.tex:120` (proof of Proposition 7.5, Step 5: "The surface and the intersection graph of its
closed covering boxes are connected"). A function on the grid whose increments between neighbours near the surface
`‖z - c‖ = R` of a cube are at most `δ` varies by at most `4d(R + 1)δ` near the surface, for `d ≥ 2`.
-/

public section

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- A line in one coordinate direction. -/
private theorem abs_sub_le_of_line {g : (Fin d → ℤ) → ℝ} {S : (Fin d → ℤ) → Prop} {δ : ℝ}
    (h : ∀ z i, S z → S (z + Pi.single i 1) → |g (z + Pi.single i 1) - g z| ≤ δ) (z : Fin d → ℤ) (i : Fin d) {a b : ℤ}
    (hS : ∀ t, min a b ≤ t → t ≤ max a b → S (Function.update z i t)) :
    |g (Function.update z i b) - g (Function.update z i a)| ≤ |((b - a : ℤ) : ℝ)| * δ := by
  wlog hab : a ≤ b generalizing a b
  · have := this (a := b) (b := a) (by simpa only [min_comm, max_comm] using hS) (by omega)
    rwa [abs_sub_comm, show a - b = -(b - a) by ring, Int.cast_neg, abs_neg] at this
  rw [min_eq_left hab, max_eq_right hab] at hS
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun t h1 h2 ↦ hS t h1 (by push_cast; omega)) (by omega)
    have e : Function.update z i (a + ((n + 1 : ℕ) : ℤ)) = Function.update z i (a + (n : ℤ)) + Pi.single i 1 := by
      ext k
      rcases eq_or_ne k i with rfl | hk
      · simp [add_assoc]
      · simp [hk]
    have h2 := h (Function.update z i (a + (n : ℤ))) i (hS _ (by omega) (by push_cast; omega))
      (by rw [← e]; exact hS _ (by omega) le_rfl)
    rw [← e] at h2
    have h3 := (abs_sub_le (g (Function.update z i (a + ((n + 1 : ℕ) : ℤ)))) (g (Function.update z i (a + (n : ℤ))))
      (g (Function.update z i a))).trans (add_le_add h2 h1)
    refine h3.trans_eq ?_
    rw [add_sub_cancel_left, add_sub_cancel_left, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    ring

/-- The cells near the surface. -/
private theorem near_of_coord {c : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R) {w : Fin d → ℤ} (h1 : ∀ k, |(w k : ℝ) - c k| ≤ R + 1) {i : Fin d}
    (h2 : R - 1 ≤ |(w i : ℝ) - c i|) : |‖(fun k ↦ (w k : ℝ)) - c‖ - R| ≤ 1 := by
  have h3 : ‖(fun k ↦ (w k : ℝ)) - c‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by linarith)).2 h1
  have h4 := norm_le_pi_norm ((fun k ↦ (w k : ℝ)) - c) i
  rw [Real.norm_eq_abs, Pi.sub_apply] at h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Chains near the surface.** -/
theorem abs_sub_le_of_near_surface (hd : 2 ≤ d) {c : Fin d → ℝ} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) {g : (Fin d → ℤ) → ℝ}
    (h : ∀ (z : Fin d → ℤ) (i : Fin d), |‖(fun k ↦ (z k : ℝ)) - c‖ - R| ≤ 1 →
      |‖(fun k ↦ ((z + Pi.single i 1 : Fin d → ℤ) k : ℝ)) - c‖ - R| ≤ 1 → |g (z + Pi.single i 1) - g z| ≤ δ)
    {z z' : Fin d → ℤ} (hz : |‖(fun k ↦ (z k : ℝ)) - c‖ - R| ≤ 1) (hz' : |‖(fun k ↦ (z' k : ℝ)) - c‖ - R| ≤ 1) :
    |g z - g z'| ≤ 4 * d * (R + 1) * δ := by
  classical
  let p : Fin d → ℤ := fun k ↦ ⌊c k + R⌋
  have hp1 (k : Fin d) : (p k : ℝ) - c k ≤ R := by linarith [Int.floor_le (c k + R)]
  have hp2 (k : Fin d) : R - 1 ≤ (p k : ℝ) - c k := by linarith [Int.lt_floor_add_one (c k + R)]
  have hp3 (k : Fin d) : |(p k : ℝ) - c k| ≤ R + 1 := abs_le.2 ⟨by linarith [hp2 k], by linarith [hp1 k]⟩
  have hp4 (k : Fin d) : R - 1 ≤ |(p k : ℝ) - c k| := (hp2 k).trans (le_abs_self _)
  suffices key : ∀ z : Fin d → ℤ, |‖(fun k ↦ (z k : ℝ)) - c‖ - R| ≤ 1 → |g p - g z| ≤ d * (2 * (R + 1)) * δ by
    have h1 := key z hz
    have h2 := key z' hz'
    rw [abs_sub_comm] at h1
    calc |g z - g z'| ≤ |g z - g p| + |g p - g z'| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  clear hz hz' z z'
  intro z hz
  have hz1 (k : Fin d) : |(z k : ℝ) - c k| ≤ R + 1 := by
    have h1 := norm_le_pi_norm ((fun k ↦ (z k : ℝ)) - c) k
    rw [Real.norm_eq_abs, Pi.sub_apply] at h1
    linarith [(abs_le.1 hz).2]
  have hbetween (k : Fin d) {t : ℤ} (h1 : min (z k) (p k) ≤ t) (h2 : t ≤ max (z k) (p k)) : |(t : ℝ) - c k| ≤ R + 1 := by
    have h3 := abs_le.1 (hz1 k)
    have h4 := abs_le.1 (hp3 k)
    refine abs_le.2 ⟨?_, ?_⟩
    · rcases min_le_iff.1 h1 with h | h <;> have : ((_ : ℤ) : ℝ) ≤ t := Int.cast_le.2 h <;> linarith
    · rcases le_max_iff.1 h2 with h | h <;> have : (t : ℝ) ≤ ((_ : ℤ) : ℝ) := Int.cast_le.2 h <;> linarith
  have hstep (k : Fin d) : |((p k - z k : ℤ) : ℝ)| ≤ 2 * (R + 1) := by
    push_cast
    rw [show (p k : ℝ) - z k = ((p k : ℝ) - c k) - ((z k : ℝ) - c k) by ring]
    exact (abs_sub _ _).trans (by linarith [hz1 k, hp3 k])
  -- a coordinate which is extremal
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ : ∃ i, R - 1 ≤ |(z i : ℝ) - c i| := by
    by_contra hcon
    push Not at hcon
    have h1 : 0 < R - 1 := (abs_nonneg _).trans_lt (hcon ⟨0, by omega⟩)
    have h2 : ‖(fun k ↦ (z k : ℝ)) - c‖ < R - 1 := (pi_norm_lt_iff h1).2 hcon
    linarith [(abs_le.1 hz).1]
  -- move the coordinates of `s` to the corner
  have hmove (s : Finset (Fin d)) (his : i ∉ s) : |g (s.piecewise p z) - g z| ≤ s.card * (2 * (R + 1)) * δ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have hij : i ≠ j := fun e ↦ his (by simp [e])
      have his' : i ∉ s := fun e ↦ his (Finset.mem_insert_of_mem e)
      have h1 := abs_sub_le_of_line (S := fun w ↦ |‖(fun k ↦ (w k : ℝ)) - c‖ - R| ≤ 1) h (s.piecewise p z) j (a := z j) (b := p j) fun t ht1 ht2 ↦ by
        refine near_of_coord hR (fun k ↦ ?_) (i := i) ?_
        · rcases eq_or_ne k j with rfl | hk
          · simpa using hbetween k ht1 ht2
          · rw [Function.update_of_ne hk]
            by_cases hks : k ∈ s
            · rw [Finset.piecewise_eq_of_mem _ _ _ hks]; exact hp3 k
            · rw [Finset.piecewise_eq_of_notMem _ _ _ hks]; exact hz1 k
        · rw [Function.update_of_ne hij, Finset.piecewise_eq_of_notMem _ _ _ his']
          exact hi
      rw [← Finset.piecewise_insert, show Function.update (s.piecewise p z) j (z j) = s.piecewise p z by
        rw [← Finset.piecewise_eq_of_notMem s p z hj, Function.update_eq_self]] at h1
      have h2 := (abs_sub_le _ _ _).trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_right (hstep j) hδ)) (ih his'))
      refine h2.trans_eq ?_
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
  have hc := hmove (Finset.univ.erase i) (Finset.notMem_erase i _)
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
    by_contra hcon
    push Not at hcon
    have : Subsingleton (Fin d) := ⟨fun a b ↦ (hcon a).trans (hcon b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.2 this
    simp at this
    omega
  have h1 := abs_sub_le_of_line (S := fun w ↦ |‖(fun k ↦ (w k : ℝ)) - c‖ - R| ≤ 1) h ((Finset.univ.erase i).piecewise p z) i (a := z i) (b := p i) fun t ht1 ht2 ↦ by
    refine near_of_coord hR (fun k ↦ ?_) (i := j) ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hbetween k ht1 ht2
      · rw [Function.update_of_ne hk, Finset.piecewise_eq_of_mem _ _ _ (by simp [hk])]; exact hp3 k
    · rw [Function.update_of_ne hj, Finset.piecewise_eq_of_mem _ _ _ (by simp [hj])]
      exact hp4 j
  rw [← Finset.piecewise_insert, Finset.insert_erase (Finset.mem_univ i), Finset.piecewise_univ,
    show Function.update ((Finset.univ.erase i).piecewise p z) i (z i) = (Finset.univ.erase i).piecewise p z by
      rw [← Finset.piecewise_eq_of_notMem (Finset.univ.erase i) p z (Finset.notMem_erase i _), Function.update_eq_self]] at h1
  have h2 := (abs_sub_le _ _ _).trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_right (hstep i) hδ)) hc)
  refine h2.trans_eq ?_
  have h3 := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  have h4 : ((Finset.univ.erase i).card : ℝ) + 1 = d := by exact_mod_cast h3
  rw [← h4]
  ring

end ScalarMultifractal.Levels.OneParent
