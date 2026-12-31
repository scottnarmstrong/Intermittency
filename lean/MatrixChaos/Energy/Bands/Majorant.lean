module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The finite product controlling the normalized band norms. -/

public section

namespace MatrixChaos.Energy

/-- The spatial rescaling factor for the unit band with `k` bands above it. -/
@[expose] noncomputable def bandsWeight (k : ℕ) : ℝ :=
  Real.exp (-(k : ℝ) - 1)

/-- The finite product that majorizes the normalized supremum norm. -/
@[expose] noncomputable def bandsMajorant (D L : ℝ) (n : ℕ) : ℝ :=
  D * ∏ k ∈ Finset.range n, (1 + L * bandsWeight k)

theorem bandsMajorant_nonneg {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ bandsMajorant D L n :=
  mul_nonneg hD (Finset.prod_nonneg fun _ _ =>
    add_nonneg zero_le_one (mul_nonneg hL (Real.exp_nonneg _)))

theorem bandsMajorant_eq (D L : ℝ) (n : ℕ) :
    bandsMajorant D L n = D + ∑ k ∈ Finset.range n, L * bandsWeight k * bandsMajorant D L k := by
  induction n with
  | zero => simp [bandsMajorant]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    conv_lhs => unfold bandsMajorant
    rw [Finset.prod_range_succ]
    unfold bandsMajorant
    ring

private theorem bandsWeight_sum_le_one (n : ℕ) : ∑ k ∈ Finset.range n, bandsWeight k ≤ 1 := by
  have h (k : ℕ) : bandsWeight k ≤ Real.exp (-(k : ℝ)) - Real.exp (-((k + 1 : ℕ) : ℝ)) := by
    have hsplit : Real.exp (-(k : ℝ)) = Real.exp 1 * bandsWeight k := by
      rw [bandsWeight, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    have hx : Real.exp (-((k + 1 : ℕ) : ℝ)) = bandsWeight k := by
      rw [bandsWeight]
      push_cast
      congr 1
      ring
    rw [hx, le_sub_iff_add_le, ← two_mul]
    have htwo := Real.add_one_le_exp (1 : ℝ)
    norm_num at htwo
    exact mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
  calc
    _ ≤ ∑ k ∈ Finset.range n, (Real.exp (-(k : ℝ)) - Real.exp (-((k + 1 : ℕ) : ℝ))) :=
      Finset.sum_le_sum fun k _ => h k
    _ = Real.exp (-(0 : ℝ)) - Real.exp (-(n : ℝ)) := by
      simpa only [← Finset.sum_neg_distrib, neg_sub, Nat.cast_zero] using
        congrArg Neg.neg (Finset.sum_range_sub (fun k : ℕ => Real.exp (-(k : ℝ))) n)
    _ ≤ 1 := by simp [Real.exp_nonneg]

theorem bandsMajorant_le {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (n : ℕ) :
    bandsMajorant D L n ≤ D * Real.exp L := by
  apply mul_le_mul_of_nonneg_left _ hD
  calc
    _ ≤ ∏ k ∈ Finset.range n, Real.exp (L * bandsWeight k) :=
      Finset.prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (mul_nonneg hL (Real.exp_nonneg _)))
        (fun k _ => (add_comm 1 (L * bandsWeight k)).le.trans (Real.add_one_le_exp _))
    _ = Real.exp (L * ∑ k ∈ Finset.range n, bandsWeight k) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ Real.exp L := Real.exp_le_exp.mpr (mul_le_of_le_one_right hL (bandsWeight_sum_le_one n))

end MatrixChaos.Energy
