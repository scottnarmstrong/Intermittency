module

public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Weighted.TransferA.Lemma

/-!
# Smallness for the Step 5 moment orders

Take the block length large enough for the exceptional threshold while
keeping all fixed multiples of (p+h) within the root moment range.
-/

public section

namespace AnomalousScaling.FirstOrder

/-- Uniform smallness in the admissible range for the polynomial and
the raised moment orders in AZ 13:421. -/
theorem exists_oneShell_smallness {κ B Q b : ℝ} (hκ : 2 / 3 < κ)
    (hB : 0 < B) (hQ : 0 < Q) (hb : 0 < b) (H : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ {γ p c : ℝ}, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
        ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
          H ≤ (h : ℝ) ∧ 1 ≤ h ∧
          Real.sqrt ((p + h) * γ) ≤ 2 * γ ^ (1 / 4 : ℝ) ∧
          γ ^ (-(1 / 128) : ℝ) * (B * (h : ℝ) * Real.sqrt ((p + h) * γ)) ≤ 1 ∧
          Q * (p + h) * γ * (h : ℝ) ^ 2 ≤ b := by
  obtain ⟨γ₁, hγ₁, hγ₁256, H₁⟩ :=
    Range.exists_block_length_threshold hκ H (a := 1 / 2) (by norm_num) 2
      (lt_min one_pos (div_pos hb (by positivity : 0 < 2 * Q)))
  obtain ⟨γ₂, hγ₂, -, H₂⟩ :=
    Range.exists_block_length_threshold hκ 0 (a := 1 / 4 - 1 / 128) (by norm_num) 1
      (show 0 < (2 * B)⁻¹ by positivity)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, (min_le_left _ _).trans hγ₁256, ?_⟩
  intro γ p c hc hr h hh
  have hγ : 0 < γ := hr.1
  have hγ' := hr.2.1.trans (min_le_left _ _)
  have hγ256 := hγ'.trans hγ₁256
  have hh1 : 1 ≤ h := (by decide : 1 ≤ 4).trans (Range.four_le_block_length hγ hγ256 hκ hh)
  have hh1' : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hroot := AnomalousScaling.Weighted.transferRange
    (by linarith only [hκ] : 0 < κ) hc
    ((min_le_left _ _).trans_lt (hγ₁256.trans_lt (by norm_num))) hr
  have hpγ : p * γ ≤ Real.sqrt γ := by
    have h := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg γ)
    rwa [mul_assoc, Real.mul_self_sqrt hγ.le, one_mul] at h
  obtain ⟨hH, hsq⟩ := H₁ γ hγ hγ' h hh
  rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat, le_min_iff] at hsq
  have hhγ : (h : ℝ) * γ ≤ Real.sqrt γ := by
    have hpw := mul_le_of_le_one_right (Real.sqrt_nonneg γ) hsq.1
    rw [← mul_assoc, Real.mul_self_sqrt hγ.le, mul_comm γ] at hpw
    exact (mul_le_mul_of_nonneg_right (show (h : ℝ) ≤ (h : ℝ) ^ 2 by
      rw [pow_two]
      exact le_mul_of_one_le_left (zero_le_one.trans hh1') hh1') hγ.le).trans hpw
  have hpH : (p + (h : ℝ)) * γ ≤ 2 * Real.sqrt γ := by
    rw [add_mul]
    linarith only [hpγ, hhγ]
  have hS : Real.sqrt ((p + h) * γ) ≤ 2 * γ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.rpow_mul_natCast hγ.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    linarith only [hpH, Real.sqrt_nonneg γ]
  refine ⟨hH, hh1, hS, ?_, ?_⟩
  · have hbnd := (H₂ γ hγ (hr.2.1.trans (min_le_right _ _)) h hh).2
    rw [Real.rpow_one] at hbnd
    calc
      _ ≤ γ ^ (-(1 / 128) : ℝ) * (B * (h : ℝ) * (2 * γ ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity)
      _ = 2 * B * (γ ^ (1 / 4 - 1 / 128 : ℝ) * (h : ℝ)) := by
        rw [Real.rpow_sub hγ, Real.rpow_neg hγ.le, div_eq_mul_inv]
        ring
      _ ≤ 2 * B * (2 * B)⁻¹ := mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · calc
      _ = Q * ((p + (h : ℝ)) * γ) * (h : ℝ) ^ 2 := by ring
      _ ≤ Q * (2 * Real.sqrt γ) * (h : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpH hQ.le) (sq_nonneg _)
      _ = (2 * Q) * (Real.sqrt γ * (h : ℝ) ^ 2) := by ring
      _ ≤ (2 * Q) * (b / (2 * Q)) := mul_le_mul_of_nonneg_left hsq.2 (by positivity)
      _ = b := by rw [mul_comm, div_mul_cancel₀ b (show 2 * Q ≠ 0 by positivity)]

/-- The upper bound on the grid moment, divided by the square root of the
block length, has the order used in the exceptional-event lemma. -/
theorem oneShell_sqrt_order_le {p γ h : ℝ} (hp : 1 ≤ p) (hγ : 0 ≤ γ) (hh : 1 ≤ h) :
    Real.sqrt ((p + h) * γ) / Real.sqrt h ≤ 2 * Real.sqrt (p * γ) := by
  have h' : 0 < h := zero_lt_one.trans_le hh
  rw [div_le_iff₀ (Real.sqrt_pos.2 h')]
  rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg (zero_le_one.trans hp) hγ)]
  have he : (p + h) * γ ≤ 2 * (p * γ * h) := by
    have hp' : p ≤ p * h := le_mul_of_one_le_right (zero_le_one.trans hp) hh
    have hh' : h ≤ p * h := le_mul_of_one_le_left h'.le hp
    exact (mul_le_mul_of_nonneg_right (show p + h ≤ 2 * (p * h) by linarith only [hp', hh']) hγ).trans_eq
      (by ring)
  refine (Real.sqrt_le_sqrt he).trans ?_
  rw [Real.sqrt_mul zero_le_two]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_left zero_le_two |>.2 (by norm_num))
    (Real.sqrt_nonneg _)

end AnomalousScaling.FirstOrder
