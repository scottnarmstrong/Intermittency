module

public import SpontaneousStochasticity.Blocks.Fields
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The final smallness choice for the local block errors -/

public section

namespace SpontaneousStochasticity.LocalBlock

private theorem localBlock_widthError_le (c1 γ : ℝ) (j : ℤ) :
    (3 : ℝ) ^ (j - Blocks.blockWidth c1 γ) ≤
      (3 : ℝ) ^ (j + 1) * Real.exp (-(c1 * Real.log 3) / Real.sqrt γ) := by
  let h := Blocks.blockWidth c1 γ
  have hh : c1 * (Real.sqrt γ)⁻¹ < (h : ℝ) + 1 := Int.lt_floor_add_one _
  calc
    _ = (3 : ℝ) ^ ((j : ℝ) - (h : ℝ)) := by rw [← Int.cast_sub, Real.rpow_intCast]
    _ ≤ (3 : ℝ) ^ ((j : ℝ) + 1 - c1 * (Real.sqrt γ)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hh])
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        ← show ((j + 1 : ℤ) : ℝ) = (j : ℝ) + 1 by push_cast; rfl,
        Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
      congr 2
      all_goals first | rfl | (rw [div_eq_mul_inv]; ring)

/-- After the cell spacings and (c_1) are fixed, the Gaussian upper
tail, the lower failure tails, and the geometric boundary errors fit
inside the last (1/8) in the source parameter choice. -/
theorem localBlock_chooseRemainingErrors (c1 Ahi Alo Ab cHi cLo : ℝ)
    (hc1 : 0 < c1) (hAhi : 0 ≤ Ahi) (hAlo : 0 ≤ Alo) (hAb : 0 ≤ Ab)
    (hcHi : 0 < cHi) (hcLo : 0 < cLo) (j : ℤ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      Ahi * Real.exp (-cHi / γ) + Alo * Real.exp (-cLo / Real.sqrt γ) +
        Ab * (3 : ℝ) ^ (j - Blocks.blockWidth c1 γ) ≤ 1 / 8 := by
  let c := min cHi (min cLo (c1 * Real.log 3))
  let A := Ahi + Alo + Ab * (3 : ℝ) ^ (j + 1)
  have hc : 0 < c := lt_min hcHi (lt_min hcLo (mul_pos hc1 (Real.log_pos (by norm_num))))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let e := (1 / 8 : ℝ) / (A + 1)
  let L := max 1 (-Real.log e)
  have he : 0 < e := by dsimp only [e]; positivity
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let g := (c / L) ^ 2
  have hg : 0 < g := by dsimp only [g]; positivity
  refine ⟨min (1 / 32) g, lt_min (by norm_num) hg, min_le_left _ _, ?_⟩
  intro γ hγ hsmall
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hs₁ : Real.sqrt γ ≤ 1 := by
    have hh := hsmall.trans ((min_le_left _ _).trans (by norm_num : (1 / 32 : ℝ) ≤ 1))
    simpa using Real.sqrt_le_sqrt hh
  have hγs : γ ≤ Real.sqrt γ := by
    calc
      _ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ.le).symm
      _ ≤ _ := mul_le_of_le_one_right hs.le hs₁
  have hroot : Real.sqrt γ ≤ c / L := by
    have hh := Real.sqrt_le_sqrt (hsmall.trans (min_le_right _ _))
    simpa only [g, Real.sqrt_sq (div_nonneg hc.le hL.le)] using hh
  have hrE : -c / Real.sqrt γ ≤ Real.log e := by
    have hh := (le_div_iff₀ hL).mp hroot
    have hh' : L ≤ c / Real.sqrt γ := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hh)
    have hlog : -Real.log e ≤ L := le_max_right _ _
    rw [neg_div]
    linarith only [hh', hlog]
  have htail (r : ℝ) (hr : c ≤ r) :
      Real.exp (-r / Real.sqrt γ) ≤ e := by
    rw [← Real.exp_log he]
    apply Real.exp_le_exp.mpr
    refine le_trans ?_ hrE
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right ‹c ≤ r› hs.le
  have hhi : Real.exp (-cHi / γ) ≤ e := by
    refine (Real.exp_le_exp.mpr ?_).trans (htail cHi (min_le_left _ _))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hcHi.le hγ hγs
  have hlo := htail cLo (min_le_of_right_le (min_le_left _ _))
  have hb := (localBlock_widthError_le c1 γ j).trans
    (mul_le_mul_of_nonneg_left (htail _ (min_le_of_right_le (min_le_right _ _))) (by positivity))
  calc
    _ ≤ Ahi * e + Alo * e + Ab * ((3 : ℝ) ^ (j + 1) * e) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hhi hAhi) (mul_le_mul_of_nonneg_left hlo hAlo))
        (mul_le_mul_of_nonneg_left hb hAb)
    _ = A * e := by dsimp only [A]; ring
    _ ≤ (A + 1) * e := mul_le_mul_of_nonneg_right (by linarith) he.le
    _ = _ := by dsimp only [e]; field_simp

end SpontaneousStochasticity.LocalBlock
