module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Summing the two geometric weight sequences

The weighted sum in AZ §7, line 344, including the loss for the far maximum.
-/

public section

open scoped ENNReal

namespace AnomalousScaling.Root

private theorem root_tsum_past_geometric_le (b : ℤ) (ρ : ℝ≥0∞) :
    (∑' l : ℤ, if l ≤ b then ρ ^ (b - l).toNat else 0) ≤ (1 - ρ)⁻¹ := by
  classical
  let f : Set.Iic b → ℕ := fun l ↦ (b - (l : ℤ)).toNat
  have hf : Function.Injective f := by
    intro l k he
    apply Subtype.ext
    have hl := l.property
    have hk := k.property
    change (l : ℤ) ≤ b at hl
    change (k : ℤ) ≤ b at hk
    change (b - (l : ℤ)).toNat = (b - (k : ℤ)).toNat at he
    omega
  have h := ENNReal.tsum_comp_le_tsum_of_injective hf (fun n ↦ ρ ^ n)
  let P (l : ℤ) := ρ ^ (b - l).toNat
  have he : (∑' l : Set.Iic b, P l) = ∑' l : ℤ, if l ≤ b then P l else 0 := by
    rw [tsum_subtype]
    simp only [Set.indicator, Set.mem_Iic]
  change (∑' l : ℤ, if l ≤ b then P l else 0) ≤ _
  rw [← he]
  exact h.trans_eq (ENNReal.tsum_geometric ρ)

/-- A single summable envelope controls the weighted far cost, the unweighted cost, and the
below-root cost with exponent (s₀ le 1/32) and root scale (c<l₁). -/
theorem root_sqrt_weights_tsum_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (l₁ l₂ : ℤ) (w : ℤ → ℝ),
      (∀ l ≤ l₁, w l ≤ 9 * (3 : ℝ) ^ (-((l₁ - l : ℤ) : ℝ))) →
      (∀ l, l₁ < l → l ≤ l₂ → w l ≤ 9 * (3 : ℝ) ^ (-((l₂ - l : ℤ) : ℝ))) →
      (∑' l : Set.Iic l₂, ENNReal.ofReal
        (Real.sqrt (w l) * (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8))) ≤ C := by
  let ρ := ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 : ℝ)))
  have hρ : ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hfin : (1 - ρ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ).ne'
  refine ⟨3 * (1 - ρ)⁻¹ + 3 * (1 - ρ)⁻¹,
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin⟩, ?_⟩
  intro l₁ l₂ w hw₁ hw₂
  let G (b l : ℤ) := if l ≤ b then ρ ^ (b - l).toNat else 0
  let X (l : ℤ) := ENNReal.ofReal (Real.sqrt (w l) * (3 : ℝ) ^ (max 0 ((l₁ : ℝ) - l) / 8))
  have harith (l b : ℤ) (h : w l ≤ 9 * (3 : ℝ) ^ (-((b - l : ℤ) : ℝ))) :
      Real.sqrt (w l) ≤ 3 * (3 : ℝ) ^ (-((b - l : ℤ) : ℝ) / 2) := by
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show Real.sqrt 9 = 3 by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_eq_rpow, ← Real.rpow_mul three_pos.le]
    congr 2
    ring
  have hgeom (l b : ℤ) (hl : l ≤ b) :
      ENNReal.ofReal (3 * (3 : ℝ) ^ (-(3 / 8 : ℝ) * ((b - l : ℤ) : ℝ))) = 3 * G b l := by
    rw [show G b l = ρ ^ (b - l).toNat from ite_eq_left hl, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by positivity : 0 ≤ (3 : ℝ) ^ (-(3 / 8 : ℝ))),
      ← Real.rpow_mul_natCast three_pos.le]
    have hcast : ((b - l).toNat : ℝ) = ((b - l : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hl)
    rw [hcast]
  classical
  calc
    _ = ∑' l : ℤ, if l ≤ l₂ then X l else 0 := by
      change (∑' l : Set.Iic l₂, X l) = _
      rw [tsum_subtype]
      simp only [Set.indicator, Set.mem_Iic]
    _ ≤ ∑' l : ℤ, (3 * G l₁ l + 3 * G l₂ l) := by
      refine ENNReal.tsum_le_tsum fun l ↦ ?_
      by_cases hl₂ : l ≤ l₂
      · rw [ite_eq_left hl₂]
        by_cases hl₁ : l ≤ l₁
        · refine le_trans ?_ le_self_add
          rw [← hgeom l l₁ hl₁]
          apply ENNReal.ofReal_le_ofReal
          have hd : (0 : ℝ) ≤ (l₁ : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast hl₁)
          change Real.sqrt _ * _ ≤ _
          rw [max_eq_right hd, ← Int.cast_sub]
          refine (mul_le_mul_of_nonneg_right (harith l l₁ (hw₁ l hl₁))
            (Real.rpow_nonneg three_pos.le _)).trans_eq ?_
          rw [mul_assoc, ← Real.rpow_add three_pos]
          congr 2
          ring
        · refine le_trans ?_ le_add_self
          rw [← hgeom l l₂ hl₂]
          apply ENNReal.ofReal_le_ofReal
          have hd : (l₁ : ℝ) - l ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hl₁)
          change Real.sqrt _ * _ ≤ _
          rw [max_eq_left hd, zero_div, Real.rpow_zero, mul_one]
          refine (harith l l₂ (hw₂ l (lt_of_not_ge hl₁) hl₂)).trans ?_
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
          have hδ : 0 ≤ ((l₂ - l : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hl₂
          linarith only [hδ]
      · simp only [ite_eq_right hl₂, zero_le]
    _ ≤ _ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      exact add_le_add (mul_le_mul_right (root_tsum_past_geometric_le l₁ ρ) 3)
        (mul_le_mul_right (root_tsum_past_geometric_le l₂ ρ) 3)

end AnomalousScaling.Root
