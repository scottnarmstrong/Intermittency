module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Summing the energy and testing the slopes

The finite-sum estimates in Step 4 (`05-lower.tex:36,38`) pass from
the energy of base cells to one scale, then retain slopes for which the
oscillation on the larger cube is controlled.
-/

public section

namespace QuenchedIntermittency

/-- Some scale contains at least two twenty-fifths of the total energy on its good
cells. The base cells outside the discarded region carry at least four fifths
of the energy and appear at at least a tenth of the scales. -/
theorem qilowC_exists_good_scale {ι : Type*} [DecidableEq ι] (T : ℕ) (hT : 0 < T)
    (P : Finset ι) (G : Fin T → Finset ι) (e : ι → ℝ) (Y : ℝ)
    (he : ∀ i, 0 ≤ e i) (hP : 4 / 5 * Y ≤ ∑ i ∈ P, e i)
    (hG : ∀ i ∈ P, T ≤ 10 * (Finset.univ.filter fun t ↦ i ∈ G t).card) :
    ∃ t, 2 / 25 * Y ≤ ∑ i ∈ G t, e i := by
  classical
  have hi (i : ι) (hi : i ∈ P) :
      ((T : ℝ) / 10) * e i ≤ ∑ t : Fin T, if i ∈ G t then e i else 0 := by
    have hc : (T : ℝ) ≤ 10 * ((Finset.univ.filter fun t ↦ i ∈ G t).card : ℝ) := by
      exact_mod_cast hG i hi
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (he i)
  have hsum : (T : ℝ) * (2 / 25 * Y) ≤ ∑ t : Fin T, ∑ i ∈ G t, e i := by
    calc
      _ = ((T : ℝ) / 10) * (4 / 5 * Y) := by ring
      _ ≤ ((T : ℝ) / 10) * ∑ i ∈ P, e i :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ ∑ i ∈ P, ∑ t : Fin T, if i ∈ G t then e i else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hi
      _ = ∑ t : Fin T, ∑ i ∈ P.filter (fun i ↦ i ∈ G t), e i := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ ≤ _ := Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ (Finset.mem_filter.1 hi).2) (fun i _ _ ↦ he i)
  by_contra! h
  have hlt : (∑ t : Fin T, ∑ i ∈ G t, e i) < ∑ _t : Fin T, 2 / 25 * Y := by
    have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    exact Finset.sum_lt_sum_of_nonempty hne (fun t _ ↦ h t)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hsum) hlt

/-- With the local energy and overlap inequalities of line 38, the good
cells passing the oscillation test retain slope mass at least `c₁ * Y`.
Here `Y` is the total energy, `m` the squared oscillation and `s` the squared slope. -/
theorem qilowC_retained_slope_mass {ι : Type*} (G : Finset ι) (w m s e : ι → ℝ)
    {Y B Cc ε : ℝ} (hY : 0 ≤ Y) (hB : 0 < B) (hCc : 0 < Cc)
    (hw : ∀ i ∈ G, 0 ≤ w i) (hm₀ : ∀ i ∈ G, 0 ≤ m i)
    (he : ∀ i ∈ G, e i ≤ 16 * Cc * (w i * (1 / 12 * s i + ε ^ 2 * m i)))
    (henergy : 2 / 25 * Y ≤ ∑ i ∈ G, e i)
    (hoverlap : ∑ i ∈ G, w i * m i ≤ B * Y) (hε : 16 * Cc * B * ε ^ 2 ≤ 1 / 25) :
    let c₁ := 3 / (200 * Cc)
    let A := B / c₁
    c₁ * Y ≤ ∑ i ∈ G.filter (fun i ↦ m i ≤ A * s i), w i * s i := by
  classical
  intro c₁ A
  have hc : 0 < c₁ := by dsimp [c₁]; positivity
  have hA : 0 < A := div_pos hB hc
  let S := ∑ i ∈ G, w i * s i
  let M := ∑ i ∈ G, w i * m i
  have henergy' : 2 / 25 * Y ≤ 16 * Cc * (1 / 12 * S + ε ^ 2 * M) := by
    refine henergy.trans ((Finset.sum_le_sum he).trans_eq ?_)
    simp only [S, M, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hm := mul_le_mul_of_nonneg_left hoverlap (show 0 ≤ 16 * Cc * ε ^ 2 by positivity)
  have hsmall := mul_le_mul_of_nonneg_right hε hY
  have hc_eq : Cc * c₁ = 3 / 200 := by dsimp [c₁]; field_simp
  have hs : 2 * c₁ * Y ≤ S := by
    apply le_of_mul_le_mul_left _ hCc
    have hh := congrArg (fun x : ℝ ↦ x * Y) hc_eq
    change Cc * c₁ * Y = 3 / 200 * Y at hh
    change M ≤ B * Y at hoverlap
    change (16 * Cc * ε ^ 2) * M ≤ _ at hm
    linarith only [henergy', hm, hsmall, hh]
  let R := G.filter (fun i ↦ ¬ m i ≤ A * s i)
  have hr : ∑ i ∈ R, w i * s i ≤ c₁ * Y := by
    apply le_of_mul_le_mul_left _ hA
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ R, w i * m i := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hiG, htest⟩ := Finset.mem_filter.1 hi
        calc
          _ = w i * (A * s i) := by ring
          _ ≤ w i * m i := mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 htest)) (hw i hiG)
      _ ≤ B * Y := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ ↦ mul_nonneg (hw i hi) (hm₀ i hi))).trans hoverlap
      _ = A * (c₁ * Y) := by dsimp [A]; field_simp
  have hsplit : (∑ i ∈ G.filter (fun i ↦ m i ≤ A * s i), w i * s i) +
      (∑ i ∈ R, w i * s i) = S := Finset.sum_filter_add_sum_filter_not _ _ _
  linarith only [hs, hr, hsplit]

end QuenchedIntermittency
