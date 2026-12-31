module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The weights of the scales of a block

For Step 5f(e) of Section 11 (`sections/12-order.tex:250–258`). The scales of the blocks with the
top scales `l₀ + j P` are the intervals `(l₀ + (j - 1) P, l₀ + j P]`. In every block the errors of
the field with the cutoff of the block have the weight `3^{-10 s max(0, i - A)}` at the `i`-th scale
above the bottom, so that the sum of the weights of one block is bounded independently of `P`.
-/

public section

namespace QuenchedIntermittency.OrderMoment

/-- The sum over the consecutive blocks. -/
theorem sum_blocks_eq (F : ℤ → ℝ) (l₀ : ℤ) (P S : ℕ) :
    ∑ j ∈ Finset.Icc 1 S, ∑ r ∈ Finset.Ioc (l₀ + (j : ℕ) * (P : ℤ) - P) (l₀ + (j : ℕ) * (P : ℤ)), F r =
      ∑ r ∈ Finset.Ioc l₀ (l₀ + S * (P : ℤ)), F r := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Finset.sum_Icc_succ_top (by lia), ih]
    have e : l₀ + ((S + 1 : ℕ) : ℤ) * (P : ℤ) - P = l₀ + S * (P : ℤ) := by push_cast; ring
    have h1 : l₀ ≤ l₀ + S * (P : ℤ) := le_add_of_nonneg_right (by positivity)
    have h2 : l₀ + S * (P : ℤ) ≤ l₀ + ((S + 1 : ℕ) : ℤ) * (P : ℤ) := by
      push_cast
      linarith only [show (0 : ℤ) ≤ P from Int.natCast_nonneg P]
    rw [e, ← Finset.Ioc_union_Ioc_eq_Ioc h1 h2, Finset.sum_union]
    exact Finset.disjoint_left.2 fun r hr hr' ↦
      absurd (Finset.mem_Ioc.1 hr).2 (not_le.2 (Finset.mem_Ioc.1 hr').1)

/-- The intervals `[l_j - P, l_j + 2]` cover every scale at most three times. -/
theorem sum_blocks_enlarged_le {F : ℤ → ℝ} (hF : ∀ r, 0 ≤ F r) (l₀ : ℤ) {P : ℕ} (hP : 2 ≤ P)
    (S : ℕ) :
    ∑ j ∈ Finset.Icc 1 S, ∑ r ∈ Finset.Icc (l₀ + (j : ℕ) * (P : ℤ) - P) (l₀ + (j : ℕ) * (P : ℤ) + 2),
      F r ≤ 3 * ∑ r ∈ Finset.Ioc (l₀ - P) (l₀ + (S + 1) * (P : ℤ)), F r := by
  have hP0 : (0 : ℤ) ≤ P := Int.natCast_nonneg P
  have hSP : (0 : ℤ) ≤ S * (P : ℤ) := by positivity
  have hone (a : ℤ) (ha : a = l₀ - P ∨ a = l₀ ∨ a = l₀ + P) :
      ∑ r ∈ Finset.Ioc a (a + S * (P : ℤ)), F r ≤
        ∑ r ∈ Finset.Ioc (l₀ - P) (l₀ + (S + 1) * (P : ℤ)), F r := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc ?_ ?_) fun r _ _ ↦ hF r
    · rcases ha with rfl | rfl | rfl <;> linarith only [hP0]
    · rcases ha with rfl | rfl | rfl <;> linarith only [hP0]
  have hj (j : ℕ) : ∑ r ∈ Finset.Icc (l₀ + (j : ℕ) * (P : ℤ) - P) (l₀ + (j : ℕ) * (P : ℤ) + 2), F r ≤
      ∑ r ∈ Finset.Ioc (l₀ - P + (j : ℕ) * (P : ℤ) - P) (l₀ - P + (j : ℕ) * (P : ℤ)), F r +
      ∑ r ∈ Finset.Ioc (l₀ + (j : ℕ) * (P : ℤ) - P) (l₀ + (j : ℕ) * (P : ℤ)), F r +
      ∑ r ∈ Finset.Ioc (l₀ + P + (j : ℕ) * (P : ℤ) - P) (l₀ + P + (j : ℕ) * (P : ℤ)), F r := by
    generalize (j : ℤ) * (P : ℤ) = q
    have hP2 : (2 : ℤ) ≤ P := by exact_mod_cast hP
    have hsub : Finset.Icc (l₀ + q - P) (l₀ + q + 2) ⊆ (Finset.Ioc (l₀ - P + q - P) (l₀ - P + q) ∪
        Finset.Ioc (l₀ + q - P) (l₀ + q)) ∪ Finset.Ioc (l₀ + P + q - P) (l₀ + P + q) := by
      intro r hr
      simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢
      lia
    have hun (A B : Finset ℤ) : ∑ r ∈ A ∪ B, F r ≤ ∑ r ∈ A, F r + ∑ r ∈ B, F r := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ hF r)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hF r).trans
      ((hun _ _).trans (add_le_add_left (hun _ _) _))
  refine (Finset.sum_le_sum fun j _ ↦ hj j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_blocks_eq, sum_blocks_eq, sum_blocks_eq]
  have h1 := hone (l₀ - P) (.inl rfl)
  have h2 := hone l₀ (.inr (.inl rfl))
  have h3 := hone (l₀ + P) (.inr (.inr rfl))
  linarith only [h1, h2, h3]

/-- The weight `3^{-10 s max(0, i - A)}`, `s = 2^{-10}`, of the `i`-th scale of a block. -/
noncomputable def blockWeight (P : ℕ) (l₀ A r : ℤ) : ℝ :=
  (3 : ℝ) ^ (-10 * (1 / 1024 : ℝ) * max 0 ((((r - l₀ - 1) % P + 1 - A : ℤ) : ℝ)))

theorem blockWeight_mem (P : ℕ) (l₀ A r : ℤ) : blockWeight P l₀ A r ∈ Set.Icc 0 1 := by
  refine ⟨Real.rpow_nonneg zero_le_three _, Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_⟩
  have := le_max_left (0 : ℝ) ((((r - l₀ - 1) % P + 1 - A : ℤ) : ℝ))
  linarith only [this]

theorem blockWeight_eq (P : ℕ) (l₀ A : ℤ) (j : ℕ) {r : ℤ}
    (hr : r ∈ Finset.Ioc (l₀ + (j : ℕ) * (P : ℤ) - P) (l₀ + (j : ℕ) * (P : ℤ))) :
    blockWeight P l₀ A r = (3 : ℝ) ^ (-10 * (1 / 1024 : ℝ) *
      max 0 (((r - (l₀ + (j : ℕ) * (P : ℤ)) + P - A : ℤ) : ℝ))) := by
  have h := Finset.mem_Ioc.1 hr
  have e : (r - l₀ - 1) % P = r - (l₀ + (j : ℕ) * (P : ℤ)) + P - 1 := by
    have e₁ : r - l₀ - 1 = r - (l₀ + (j : ℕ) * (P : ℤ)) + P - 1 + (P : ℤ) * (j - 1) := by ring
    rw [e₁, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by lia) (by lia)
  rw [blockWeight, e, sub_add_cancel]

/-- The sum of the weights of one block is at most `A + C`. -/
theorem exists_sum_blockWeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ) (l₀ : ℤ) (A : ℕ) (S : ℕ),
      ∑ r ∈ Finset.Ioc l₀ (l₀ + S * (P : ℤ)), blockWeight P l₀ A r ≤ (A + C) * S := by
  let ρ : ℝ := (3 : ℝ) ^ (-10 * (1 / 1024 : ℝ))
  have hρ : 0 < ρ := by positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hgeo := summable_geometric_of_lt_one hρ.le hρ₁
  refine ⟨∑' n : ℕ, ρ ^ n, hgeo.tsum_pos (fun n ↦ by positivity) 0 (by positivity),
    fun P l₀ A S ↦ ?_⟩
  rw [← sum_blocks_eq, mul_comm]
  have hS : (S : ℝ) = ((Finset.Icc 1 S).card : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [hS, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_
  set l := l₀ + (j : ℕ) * (P : ℤ) with hl
  let f (r : ℤ) : ℕ := (r - l + P - A).toNat
  have hterm (r : ℤ) (hr : r ∈ Finset.Ioc (l - P) l) : blockWeight P l₀ A r = ρ ^ f r := by
    rw [blockWeight_eq P l₀ A j hr, ← Real.rpow_mul_natCast zero_le_three]
    congr 2
    have : ((f r : ℕ) : ℤ) = max 0 (r - l + P - A) := by
      rw [Int.toNat_eq_max, max_comm]
    rw [← Int.cast_natCast (R := ℝ) (f r), this, Int.cast_max, Int.cast_zero]
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ≤ l - P + A)]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun r _ ↦ (blockWeight_mem P l₀ A r).2).trans ?_
    rw [nsmul_eq_mul, mul_one]
    have : ((Finset.Ioc (l - P) l).filter (· ≤ l - P + A)).card ≤ A := by
      refine (Finset.card_le_card (t := Finset.Ioc (l - P) (l - P + A)) fun r hr ↦ ?_).trans ?_
      · have h := Finset.mem_filter.1 hr
        exact Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 h.1).1, h.2⟩
      · rw [Int.card_Ioc]
        lia
    exact_mod_cast this
  · rw [Finset.sum_congr rfl fun r hr ↦ hterm r (Finset.mem_filter.1 hr).1,
      ← Finset.sum_image (g := f) (f := fun n ↦ ρ ^ n) fun a ha b hb hab ↦ ?_]
    · exact hgeo.sum_le_tsum _ fun n _ ↦ by positivity
    · have h₁ := (Finset.mem_filter.1 ha).2
      have h₂ := (Finset.mem_filter.1 hb).2
      dsimp only [f] at hab
      lia

end QuenchedIntermittency.OrderMoment
