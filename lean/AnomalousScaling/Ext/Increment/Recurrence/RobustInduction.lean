module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval

/-!
# The induction over the scales of a residue

AZ, proof of Lemma 14.17 (`sections/14-increments.tex:230`): the maximum `𝖬'_a` of the robust means
is bounded, by induction on `a` from the leaf estimate, by the maximum of the profile over the
smaller scales of the residue.
-/

public section

open scoped ENNReal

namespace AnomalousScaling

variable {p : ℝ} {K A B : ℝ≥0∞} {R x : ℤ → ℝ≥0∞} {b : ℤ}

/-- `(𝖬'_a)^{1/p} ≤ 2K + 2A B^{1/p}` when the profile is at most `B` at the smaller scales. -/
theorem robustMax_rpow_le_of_leaf (hp : 0 < p) (hx : ∀ a, 0 ≤ a → a < b → x a ≤ B)
    (hleaf : ∀ a, 1 ≤ a → a ≤ b → R a ^ (1 / p) ≤ A * x (a - 1) ^ (1 / p) +
      2⁻¹ * max (K ^ p) ((Finset.Icc 1 (a - 2)).sup R) ^ (1 / p)) :
    ∀ a ≤ b, max (K ^ p) ((Finset.Icc 1 a).sup R) ^ (1 / p) ≤ 2 * K + 2 * (A * B ^ (1 / p)) := by
  have hp1 : 0 < 1 / p := one_div_pos.2 hp
  have hK : (K ^ p) ^ (1 / p) = K := by rw [one_div, ENNReal.rpow_rpow_inv hp.ne']
  have hhalf (y : ℝ≥0∞) : 2⁻¹ * (2 * y) = y :=
    ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top
  have key : ∀ (k : ℕ) (a : ℤ), a ≤ k → a ≤ b →
      max (K ^ p) ((Finset.Icc 1 a).sup R) ^ (1 / p) ≤ 2 * K + 2 * (A * B ^ (1 / p)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a hak hab
      rw [← ENNReal.le_rpow_inv_iff hp1]
      refine max_le ?_ (Finset.sup_le fun a' ha' ↦ ?_) <;> rw [ENNReal.le_rpow_inv_iff hp1]
      · rw [hK, two_mul]
        exact le_add_right le_self_add
      · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ha'
        have hk : 0 < k := by omega
        have h3 := ih (k - 1) (by omega) (a' - 2) (by omega) (by omega)
        refine (hleaf a' h1 (h2.trans hab)).trans ?_
        have h4 : A * x (a' - 1) ^ (1 / p) ≤ A * B ^ (1 / p) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow (hx _ (by omega) (by omega)) hp1.le) _
        refine (add_le_add h4 (mul_le_mul_right h3 _)).trans ?_
        rw [← mul_add, hhalf, two_mul (K + _)]
        exact add_le_add le_add_self le_rfl
  exact fun a hab ↦ key a.toNat a (Int.self_le_toNat a) hab

/-- `𝖬'_a ≤ (4K + 2A)^p B` when moreover `B ≥ 1/2`. -/
theorem robustMax_le_of_leaf (hp : 1 ≤ p) (hB : 2⁻¹ ≤ B) (hx : ∀ a, 0 ≤ a → a < b → x a ≤ B)
    (hleaf : ∀ a, 1 ≤ a → a ≤ b → R a ^ (1 / p) ≤ A * x (a - 1) ^ (1 / p) +
      2⁻¹ * max (K ^ p) ((Finset.Icc 1 (a - 2)).sup R) ^ (1 / p)) {a : ℤ} (ha : a ≤ b) :
    max (K ^ p) ((Finset.Icc 1 a).sup R) ≤ (4 * K + 2 * A) ^ p * B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 < 1 / p := one_div_pos.2 hp0
  have hB1 : (2⁻¹ : ℝ≥0∞) ≤ B ^ (1 / p) := by
    refine le_trans ?_ (ENNReal.rpow_le_rpow hB hp1.le)
    conv_lhs => rw [← ENNReal.rpow_one 2⁻¹]
    exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.inv_le_one.2 one_le_two)
      ((div_le_one hp0).2 hp)
  have h := robustMax_rpow_le_of_leaf hp0 hx hleaf a ha
  have h2 : 2 * K ≤ 4 * K * B ^ (1 / p) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hB1 (4 * K))
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_right_comm, mul_assoc 2 2,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have h3 := ENNReal.rpow_le_rpow (h.trans (add_le_add h2 (mul_assoc 2 A _).ge)) hp0.le
  rw [one_div, ENNReal.rpow_inv_rpow hp0.ne', ← add_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.rpow_inv_rpow hp0.ne'] at h3
  exact h3

end AnomalousScaling
