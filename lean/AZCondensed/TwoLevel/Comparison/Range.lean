module

public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Maximal.Order.Small

/-! # Local gap bounds in the two-level parameter range -/

public section

namespace AZCondensed.TwoLevel

/-- The order bounds of Section 5 with the fixed local gap (3Jh). -/
theorem exists_twoLevel_scale_bounds (J : ℕ) (hJ : 1 ≤ J) :
    ∃ δ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ min δ (1 / 4) →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ 1 →
      1 ≤ blockLength γ ∧ 3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) ∧
      (blockLength γ : ℝ) * Real.sqrt γ ≤ 1 ∧ (3 : ℝ) ^ (-blockLength γ) ≤ Real.sqrt γ := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ₃ : 0 < 3 * (J : ℝ) := by linarith only [hJ']
  obtain ⟨δ, hδ, hsmall⟩ := Maximal.order_small_bounds (3 * (J : ℝ))⁻¹ (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro γ hγ hγmax p hp hrange
  have hlog := Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ
    (lt_of_le_of_lt (hγmax.trans (min_le_right ..)) (by norm_num : (1 / 4 : ℝ) < 1))
  have hh : 1 ≤ blockLength γ := Int.add_one_le_iff.2
    (Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 hlog.ne)))
  have hh' : (1 : ℝ) ≤ blockLength γ := by exact_mod_cast hh
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hpos : 0 < γ * (blockLength γ : ℝ) := by positivity
  have hrange' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [neg_div, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    have hs : Real.sqrt (γ * (blockLength γ : ℝ)) * p ≤ 1 := by
      apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hp0) zero_le_one).1
      rw [mul_pow, Real.sq_sqrt hpos.le, one_pow, mul_comm, ← mul_assoc]
      exact hrange
    simpa only [mul_one] using (le_inv_mul_iff₀ (Real.sqrt_pos.2 hpos)).2 hs
  obtain ⟨hdecay, hsmall'⟩ := hsmall γ hγ hγmax p hp hrange'
  have hroot := Real.sqrt_le_sqrt (show γ ≤ p * γ from le_mul_of_one_le_left hγ.le (by linarith only [hp]))
  have hpow : (blockLength γ : ℝ) ≤ (blockLength γ : ℝ) ^ 4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hh' (show 1 ≤ (4 : ℕ) by decide))
  have hprod := (mul_le_mul hpow hroot (Real.sqrt_nonneg _) (by positivity)).trans hsmall'
  refine ⟨hh, ?_, hprod.trans (inv_le_one_of_one_le₀ (by linarith only [hJ'])), hdecay⟩
  rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow]
  have hscaled : (3 * (J : ℝ)) * ((blockLength γ : ℝ) * Real.sqrt γ) ≤ 1 :=
    (le_inv_mul_iff₀ hJ₃).1 (by simpa only [mul_one] using hprod)
  simpa only [mul_one] using (le_inv_mul_iff₀ (Real.sqrt_pos.2 hγ)).2
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hscaled :
      Real.sqrt γ * (3 * (J : ℝ) * blockLength γ) ≤ 1)

end AZCondensed.TwoLevel
