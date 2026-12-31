module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import ScalarMultifractal.Oscillation.Depth.Bands

/-!
# The recursion from the three band bounds

`sections/06-pressure.tex:121-124` (e.pr.recursion). If the depths `j < J` cost `C₁ (m+3)^{C₁} s`, the depths
`J ≤ j ≤ 8m` cost `C₂ (m+3)^{C₂} 3^{βj} V' + C₃ 3^{-2m}` (the mixed estimate) and the depths `j > 8m` cost
`C₄ 3^{(m+j)/2}`, with `s ≥ 3/4` and `J ≥ B log₃(m+3)`, then the series of Step 1 is at most `a (m+3)^{C₁} s + ½ V'`.
-/

public section

open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Depth

/-- **Step 3, the recursion from the band bounds.** `B` and `m₁` depend only on `C_d` and the constant `C₂` of the mixed
estimate; `a` depends also on `C₁`, which may depend on `B`, and on `C₃`, `C₄`. With `s = 𝒮_p(m)^{1/p}`. -/
theorem exists_recursion_of_bands {Cd C₂ : ℝ} (hCd : 0 ≤ Cd) (hC₂ : 0 ≤ C₂) :
    ∃ B : ℝ, 0 < B ∧ ∃ m₁ : ℕ, ∀ C₁ C₃ C₄ : ℝ, 0 ≤ C₁ → 0 ≤ C₃ → 0 ≤ C₄ → ∃ a : ℝ, 0 ≤ a ∧
      ∀ β ≤ (1 / 2 : ℝ), ∀ m J : ℕ, m₁ ≤ m → B * Real.logb 3 ((m : ℝ) + 3) ≤ J →
      ∀ (b : ℕ → ℝ≥0∞) (s U V' : ℝ≥0∞), ENNReal.ofReal (3 / 4) ≤ s →
        U ≤ ENNReal.ofReal Cd * ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) * b j →
        (∀ j < J, b j ≤ ENNReal.ofReal (C₁ * ((m : ℝ) + 3) ^ C₁) * s) →
        (∀ j, J ≤ j → j ≤ 8 * m → b j ≤ ENNReal.ofReal (C₂ * ((m : ℝ) + 3) ^ C₂ * (3 : ℝ) ^ (β * j)) * V' +
          ENNReal.ofReal (C₃ * (3 : ℝ) ^ (-(2 * (m : ℝ))))) →
        (∀ j, 8 * m < j → b j ≤ ENNReal.ofReal (C₄ * (3 : ℝ) ^ (((m : ℝ) + j) / 2))) →
        U ≤ ENNReal.ofReal (a * ((m : ℝ) + 3) ^ C₁) * s + 2⁻¹ * V' := by
  obtain ⟨B, hB, m₁, H⟩ := exists_band_threshold (C := (Cd + 1) * C₂) (by positivity)
  refine ⟨B, hB, m₁, fun C₁ C₃ C₄ h₁ h₃ h₄ ↦ ⟨Cd * (9 / 4 * C₁ + 4 / 3 * (9 / 4 * C₃ + 50 * C₄)), by positivity,
    fun β hβ m J hm hJ b s U V' hs hU hb₁ hb₂ hb₃ ↦ ?_⟩⟩
  have hM : (1 : ℝ) ≤ (m : ℝ) + 3 := by linarith [m.cast_nonneg (α := ℝ)]
  have hMC : (1 : ℝ) ≤ ((m : ℝ) + 3) ^ C₁ := Real.one_le_rpow hM h₁
  set W := ∑' i : ℕ, ENNReal.ofReal ((((i + J : ℕ) : ℝ) + 1) * (3 : ℝ) ^ (-((1 - β) * ((i + J : ℕ) : ℝ))))
  have hsum := tsum_bands_le (a := b) (J := J) (m := m) (β := β) (Y := ENNReal.ofReal (C₂ * ((m : ℝ) + 3) ^ C₂) * V')
    (R := ENNReal.ofReal C₃) (Z := ENNReal.ofReal C₄) hb₁ (fun j h h' ↦ (hb₂ j h h').trans (by
      rw [ENNReal.ofReal_mul (by positivity), mul_right_comm]
      gcongr
      exact mul_le_of_le_one_right h₃ (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith [m.cast_nonneg (α := ℝ)])))) fun j h ↦ (hb₃ j h).trans_eq (ENNReal.ofReal_mul h₄)
  have hmid : ENNReal.ofReal Cd * (ENNReal.ofReal (C₂ * ((m : ℝ) + 3) ^ C₂) * V' * W) ≤ 2⁻¹ * V' := by
    have h : ENNReal.ofReal Cd * ENNReal.ofReal (C₂ * ((m : ℝ) + 3) ^ C₂) * W ≤ 2⁻¹ := by
      refine le_trans (mul_le_mul' ?_ le_rfl) (H β hβ m J hm hJ)
      rw [← ENNReal.ofReal_mul hCd, ← mul_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul (by nlinarith)
        (Real.rpow_le_rpow_of_exponent_le hM (by nlinarith)) (by positivity) (by positivity))
    calc _ = ENNReal.ofReal Cd * ENNReal.ofReal (C₂ * ((m : ℝ) + 3) ^ C₂) * W * V' := by ring
      _ ≤ _ := mul_le_mul' h le_rfl
  have htail : 50 * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(7 / 2 * (m : ℝ))) ≤ 50 := by
    have h1 : (m : ℝ) + 1 ≤ (3 : ℝ) ^ (7 / 2 * (m : ℝ)) := by
      have h := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) m
      have h' : (3 : ℝ) ^ (m : ℝ) ≤ (3 : ℝ) ^ (7 / 2 * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [m.cast_nonneg (α := ℝ)])
      rw [Real.rpow_natCast] at h'
      norm_num at h
      linarith [m.cast_nonneg (α := ℝ)]
    rw [Real.rpow_neg (by norm_num), mul_assoc, ← div_eq_mul_inv]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).2 h1)
  have hrest : ENNReal.ofReal (9 / 4) * (ENNReal.ofReal (C₁ * ((m : ℝ) + 3) ^ C₁) * s) +
      (ENNReal.ofReal (9 / 4) * ENNReal.ofReal C₃ +
        ENNReal.ofReal C₄ * ENNReal.ofReal (50 * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(7 / 2 * (m : ℝ))))) ≤
      ENNReal.ofReal ((9 / 4 * C₁ + 4 / 3 * (9 / 4 * C₃ + 50 * C₄)) * ((m : ℝ) + 3) ^ C₁) * s := by
    have h1 : ENNReal.ofReal (9 / 4) * ENNReal.ofReal C₃ +
        ENNReal.ofReal C₄ * ENNReal.ofReal (50 * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(7 / 2 * (m : ℝ)))) ≤
        ENNReal.ofReal (4 / 3 * (9 / 4 * C₃ + 50 * C₄) * ((m : ℝ) + 3) ^ C₁) * s := by
      refine le_trans ?_ (mul_le_mul' le_rfl hs)
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul h₄, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := mul_le_mul_of_nonneg_left htail h₄
      have h3 := mul_le_mul_of_nonneg_left hMC (show 0 ≤ 9 / 4 * C₃ + 50 * C₄ by positivity)
      linarith
    refine (add_le_add le_rfl h1).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  refine hU.trans ((mul_le_mul' le_rfl hsum).trans ?_)
  calc _ = ENNReal.ofReal Cd * (ENNReal.ofReal (9 / 4) * (ENNReal.ofReal (C₁ * ((m : ℝ) + 3) ^ C₁) * s) +
        (ENNReal.ofReal (9 / 4) * ENNReal.ofReal C₃ +
          ENNReal.ofReal C₄ * ENNReal.ofReal (50 * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(7 / 2 * (m : ℝ)))))) +
        ENNReal.ofReal Cd * (ENNReal.ofReal (C₂ * ((m : ℝ) + 3) ^ C₂) * V' * W) := by ring
    _ ≤ _ := add_le_add ((mul_le_mul' le_rfl hrest).trans_eq (by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCd, mul_assoc Cd])) hmid

end ScalarMultifractal.Oscillation.Depth
