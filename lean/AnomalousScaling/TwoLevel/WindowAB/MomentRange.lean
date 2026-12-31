module

public import AnomalousScaling.Common.Range.Arithmetic
public import AnomalousScaling.Frozen.Defs.admissibleRange
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Moment ranges and weights for the window argument

Small disorder allows moments up to a fixed multiple of (p+h). The
exceptional-event threshold remains at least (h^{-3}) after normalizing
the sum, including the additional (h^{-1/2}) in the grid estimate.
-/

public section

open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- Uniform room for the enlarged orders, with a simultaneously small top norm
and arbitrarily large block length. -/
theorem exists_two_window_moment_room {κ A R a₀ H : ℝ} (hκ : 2 / 3 < κ) (hA : 0 < A)
    (hR : 0 < R) (ha₀ : 0 < a₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 256 ∧
      ∀ {γ p c : ℝ}, (γ, p) ∈ admissibleRange κ c δ → c ≤ 1 →
        let h := (blockLength κ γ).toNat
        (1 : ℝ) ≤ h ∧ H ≤ h ∧ A * Real.sqrt (p * γ) ≤ 1 ∧
          R * (p + h) ≤ a₀ / (γ * (h : ℝ) ^ 2) := by
  obtain ⟨δ₁, hδ₁, hδ₁max, H₁⟩ := Range.exists_block_length_threshold hκ H
    (a := 1 / 4) (by norm_num) 0 (inv_pos.2 hA)
  obtain ⟨δ₂, hδ₂, _, H₂⟩ := Range.exists_block_length_threshold hκ 0
    (a := 1 / 2) (by norm_num) 3 (show 0 < a₀ / (2 * R) by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁max, ?_⟩
  intro γ p c hr hc h
  have hγ : 0 < γ := hr.1
  have hγ₁ : γ ≤ δ₁ := hr.2.1.trans (min_le_left _ _)
  have hγmax := hγ₁.trans hδ₁max
  have hγ1 : γ ≤ 1 := hγmax.trans (by norm_num)
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hh : (h : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))
  have h4 := Range.four_le_block_length hγ hγmax hκ hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hh0 : 0 < h := by omega
  have hpc : p ≤ c * (γ * (h : ℝ)) ^ (-(1 / 2) : ℝ) := by
    rw [← Int.cast_natCast, hh]
    exact hr.2.2.2
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.2 (by positivity))] at hpc
  have hc0 : 0 ≤ c := (mul_nonneg hp0 (Real.sqrt_nonneg _)).trans hpc
  have hpc' := pow_le_pow_left₀ (mul_nonneg hp0 (Real.sqrt_nonneg _)) hpc 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at hpc'
  have hpγ := Range.mul_gamma_le_range hγ.le hh0 hc0 hc hpc'
  have hb₁ := H₁ γ hγ hγ₁ h hh
  have hγpow : γ ^ (1 / 4 : ℝ) ≤ A⁻¹ := by simpa only [Real.rpow_zero, mul_one] using hb₁.2
  have hsqrt := (Range.root_range_bounds hγ.le hh0 hpγ).1
  have hsmall : A * Real.sqrt (p * γ) ≤ 1 := by
    calc
      _ ≤ A * (γ ^ (1 / 4 : ℝ) * (h : ℝ) ^ (-1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt hA.le
      _ ≤ A * γ ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.rpow_nonneg hγ.le _)
          (Real.rpow_le_one_of_one_le_of_nonpos hh1 (by norm_num))) hA.le
      _ ≤ A * A⁻¹ := mul_le_mul_of_nonneg_left hγpow hA.le
      _ = 1 := mul_inv_cancel₀ hA.ne'
  have hb₂ := (H₂ γ hγ (hr.2.1.trans (min_le_right _ _)) h hh).2
  rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hb₂
  have hph : γ * (h : ℝ) ^ 2 * (p + h) ≤ 2 * (Real.sqrt γ * (h : ℝ) ^ 3) := by
    have H := (Range.root_range_bounds hγ.le hh0 hpγ).2
    have hpow : (h : ℝ) ^ (3 / 2 : ℝ) ≤ (h : ℝ) ^ (3 : ℕ) := by
      exact (Real.rpow_le_rpow_of_exponent_le hh1 (show (3 / 2 : ℝ) ≤ 3 by norm_num)).trans_eq
        (Real.rpow_natCast _ _)
    have hγs : γ ≤ Real.sqrt γ := by
      have h := mul_le_of_le_one_right (Real.sqrt_nonneg γ) (Real.sqrt_le_one.2 hγ1)
      rwa [← sq, Real.sq_sqrt hγ.le] at h
    linarith only [H, mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg γ),
      mul_le_mul_of_nonneg_right hγs (show 0 ≤ (h : ℝ) ^ 3 by positivity)]
  refine ⟨hh1, hb₁.1, hsmall, ?_⟩
  rw [le_div_iff₀ (by positivity),
    show R * (p + h) * (γ * (h : ℝ) ^ 2) = R * (γ * (h : ℝ) ^ 2 * (p + h)) by ring]
  refine (mul_le_mul_of_nonneg_left (hph.trans (mul_le_mul_of_nonneg_left hb₂ (by norm_num)))
    hR.le).trans_eq ?_
  field_simp

/-- Average the scale errors before applying the rare-event threshold. For the
grid maximum the second normalization also removes a factor (sqrt h). -/
theorem two_window_threshold_weights {Nstar h : ℕ} {t : ℝ}
    (hh : (1 : ℝ) ≤ h) (ht : 0 < t) (hlarge : (Nstar + 1 : ℝ) / t ≤ h) :
    let a := ((Nstar : ℝ) * h + 1)⁻¹
    0 < a ∧ 0 < a * (Real.sqrt h)⁻¹ ∧
      (h : ℝ) ^ (-3 : ℝ) ≤ t * a ∧ (h : ℝ) ^ (-3 : ℝ) ≤ t * (a * (Real.sqrt h)⁻¹) := by
  intro a
  have ha : 0 < a := by dsimp only [a]; positivity
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh
  have hs : Real.sqrt h ≤ h := (Real.sqrt_le_left hh0.le).2
    (by simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hh hh0.le)
  have hs0 : 0 < Real.sqrt h := Real.sqrt_pos.2 hh0
  have hden : 0 < (Nstar : ℝ) * h + 1 := by positivity
  have hq : (Nstar : ℝ) + 1 ≤ h * t := (div_le_iff₀ ht).1 hlarge
  have hcap : ((Nstar : ℝ) * h + 1) * Real.sqrt h ≤ t * (h : ℝ) ^ 3 := by
    calc
      _ ≤ (((Nstar : ℝ) + 1) * h) * h := mul_le_mul
        (by linarith only [hh]) hs hs0.le (by positivity)
      _ ≤ (h * t * h) * h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hq hh0.le) hh0.le
      _ = _ := by ring
  have hgrid : (h : ℝ) ^ (-3 : ℝ) ≤ t * (a * (Real.sqrt h)⁻¹) := by
    dsimp only [a]
    rw [Real.rpow_neg hh0.le, Real.rpow_ofNat, ← mul_inv, ← div_eq_mul_inv,
      le_div_iff₀ (mul_pos hden hs0)]
    rw [← div_eq_inv_mul, div_le_iff₀ (pow_pos hh0 3)]
    exact hcap
  have hle : (Real.sqrt (h : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hh)
  exact ⟨ha, mul_pos ha (inv_pos.2 hs0), hgrid.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ha.le hle) ht.le), hgrid⟩

end AnomalousScaling.TwoLevel
