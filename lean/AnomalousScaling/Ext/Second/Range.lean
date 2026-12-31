module

public import AnomalousScaling.Ext.Second.OrderRange
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Proof.Recurrence.Parameters
import Mathlib.Tactic.Linarith

/-! # The ranges from order `a`, and block-length arithmetic in the pressure range

`orderRange a` is the range `𝓡(c, γ₀)` with the lower order `a` in place of `2`: it is
`admissibleRange` for `a = 2` and `pressureRange` (*The multifractal structure*'s `𝓡₁`) for `a = 1`.
The estimates of AZ Section 11 are proved for every `a ≥ 1` from the corresponding estimates of
Theorem 9.2, so that the same proof gives the statements at the orders from two and from one.

The facts `p²γh ≤ c²`, `p²γ ≤ 1`, `p√γ ≤ 1`, `(p+5)γ ≤ 1` and `4 ≤ h` for `(γ, p)` in *The
multifractal structure*'s range `𝓡₁(c, γ₀)`, `p ≥ 1` (`recurrence_blockLength_range` is the
order-two statement).
-/

public section

namespace AnomalousScaling.Second

/-- The range from order `a ≥ 1` lies in the pressure range. -/
theorem orderRange_subset_pressureRange {a : ℝ} (ha : 1 ≤ a) (κ c γ₀ : ℝ) :
    orderRange a κ c γ₀ ⊆ pressureRange κ c γ₀ :=
  fun _ h ↦ ⟨h.1, h.2.1, ha.trans h.2.2.1, h.2.2.2⟩

/-- The block-length arithmetic of the range `𝓡₁(c, γ₀)`: for `2 ≤ p` it is
`recurrence_blockLength_range`, and for `1 ≤ p < 2` the bounds follow from `γ ≤ 1 / 256`. -/
theorem pressure_blockLength_range {κ c γ₀ γ p : ℝ} (hκ : 2 / 3 < κ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ₀ : γ₀ ≤ 1 / 256) (hr : (γ, p) ∈ pressureRange κ c γ₀) :
    let h := (blockLength κ γ).toNat
    (h : ℤ) = blockLength κ γ ∧ 4 ≤ h ∧ p ^ 2 * γ * h ≤ c ^ 2 ∧
      p ^ 2 * γ ≤ 1 ∧ p * Real.sqrt γ ≤ 1 ∧ (p + 5) * γ ≤ 1 := by
  obtain ⟨hγ, hγle, hp, hr⟩ := hr
  dsimp only at hγ hγle hp hr
  rcases le_or_gt 2 p with h2 | h2
  · exact Proof.recurrence_blockLength_range hκ hc hc1 hγ₀ ⟨hγ, hγle, h2, hr⟩
  intro h
  have hnn : 0 ≤ blockLength κ γ :=
    Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _))
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hnn
  have h4 : 4 ≤ h := Range.four_le_block_length hγ (hγle.trans hγ₀) hκ hh
  have hX : 0 < γ * h := mul_pos hγ (by exact_mod_cast (show 0 < h by omega))
  have hr' : p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    rwa [show ((blockLength κ γ : ℤ) : ℝ) = h by exact_mod_cast hh.symm] at hr
  have hsq : ((γ * h) ^ (-(1 / 2 : ℝ))) ^ 2 = (γ * h)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by
      norm_num, Real.rpow_neg_one]
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hγ1 : γ ≤ 1 / 256 := hγle.trans hγ₀
  have hpγ : p ^ 2 * γ ≤ 1 := by nlinarith only [h2, hp, hγ, hγ1, mul_pos hγ hγ]
  refine ⟨hh, h4, ?_, hpγ, ?_, by nlinarith only [h2, hγ, hγ1]⟩
  · have h1 := pow_le_pow_left₀ hp0 hr' 2
    rw [mul_pow, hsq] at h1
    calc p ^ 2 * γ * h = p ^ 2 * (γ * h) := by ring
      _ ≤ c ^ 2 * (γ * h)⁻¹ * (γ * h) := mul_le_mul_of_nonneg_right h1 hX.le
      _ = c ^ 2 := by rw [mul_assoc, inv_mul_cancel₀ hX.ne', mul_one]
  · rw [← Real.sqrt_sq hp0, ← Real.sqrt_mul (sq_nonneg p)]
    exact Real.sqrt_le_one.2 hpγ

/-- The membership in a range from order `a ≥ 1` gives the facts of `pressure_blockLength_range`. -/
theorem orderRange_blockLength_range {a κ c γ₀ γ p : ℝ} (ha : 1 ≤ a) (hκ : 2 / 3 < κ) (hc : 0 < c)
    (hc1 : c ≤ 1) (hγ₀ : γ₀ ≤ 1 / 256) (hr : (γ, p) ∈ orderRange a κ c γ₀) :
    let h := (blockLength κ γ).toNat
    (h : ℤ) = blockLength κ γ ∧ 4 ≤ h ∧ p ^ 2 * γ * h ≤ c ^ 2 ∧
      p ^ 2 * γ ≤ 1 ∧ p * Real.sqrt γ ≤ 1 ∧ (p + 5) * γ ≤ 1 :=
  pressure_blockLength_range hκ hc hc1 hγ₀ (orderRange_subset_pressureRange ha _ _ _ hr)

end AnomalousScaling.Second
