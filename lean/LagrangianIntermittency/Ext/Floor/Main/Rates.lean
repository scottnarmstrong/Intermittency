module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # The power of three used in Proposition 3.16(b)

`sections/06-floor.tex:219`. -/

public section

namespace LagrangianIntermittency

/-- The selected depth parameter balances the two contributions to the cell moment. -/
theorem floorMain_choose_scale (d : ℕ) (hd : 2 ≤ d) (rstar : ℕ) {D a : ℝ}
    (hD : 1 ≤ D) (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (M : ℝ), 0 < M → ∀ p : ℝ, C * M ≤ p →
        ∃ r : ℕ, rstar ≤ r ∧
          let β := c * M * Real.log (p / M) ^ ((1 : ℝ) / ((d : ℝ) - 1))
          β * Real.log 3 ≤ a * (M * (3 : ℝ) ^ r) ∧
          M * (3 : ℝ) ^ r ≤ p * Real.exp (-(D * ((3 : ℝ) ^ r) ^ (d - 1))) := by
  let e : ℕ := d - 1
  have he : 1 ≤ e := by dsimp [e]; omega
  have heR : (e : ℝ) = (d : ℝ) - 1 := by rw [show e = d - 1 by rfl, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast he
  let C := Real.exp (2 * D * ((3 : ℝ) ^ rstar) ^ e)
  let c := a / (3 * (2 * D) ^ ((1 : ℝ) / (e : ℝ)) * Real.log 3)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨c, C, by dsimp [c]; positivity, Real.one_le_exp (by positivity), ?_⟩
  intro M hM p hp
  have hpM : C ≤ p / M := (le_div_iff₀ hM).2 hp
  have hpM₀ : 0 < p / M := (Real.exp_pos _).trans_le hpM
  let X := Real.log (p / M) / (2 * D)
  have hXstar : ((3 : ℝ) ^ rstar) ^ e ≤ X := by
    have hlog := Real.log_le_log (Real.exp_pos _) hpM
    rw [Real.log_exp] at hlog
    exact (le_div_iff₀ (by positivity)).2 (by linarith only [hlog])
  have hX : 1 ≤ X :=
    (one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))).trans hXstar
  let T := X ^ ((1 : ℝ) / (e : ℝ))
  have hT : 1 ≤ T := Real.one_le_rpow hX (by positivity)
  have hTe : T ^ e = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ X)]
    rw [one_div_mul_cancel (by positivity : (e : ℝ) ≠ 0), Real.rpow_one]
  obtain ⟨r, hrT, hTr⟩ := exists_nat_pow_near hT (by norm_num : (1 : ℝ) < 3)
  have hs : (3 : ℝ) ^ rstar ≤ T := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : e ≠ 0)).mp
    rwa [hTe]
  have hr : rstar ≤ r := by
    have ht := hs.trans_lt hTr
    rw [pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)] at ht
    omega
  refine ⟨r, hr, ?_, ?_⟩
  · have hTeq : Real.log (p / M) ^ ((1 : ℝ) / (e : ℝ)) =
        (2 * D) ^ ((1 : ℝ) / (e : ℝ)) * T := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ 2 * D) (zero_le_one.trans hX)]
      congr 1
      dsimp [X]
      field_simp
    rw [← heR, hTeq]
    have hTr' : T ≤ 3 * (3 : ℝ) ^ r := by rw [← pow_succ']; exact hTr.le
    have hden : 0 < (2 * D) ^ ((1 : ℝ) / (e : ℝ)) := by positivity
    calc c * M * ((2 * D) ^ ((1 : ℝ) / (e : ℝ)) * T) * Real.log 3
        = a * (M * (T / 3)) := by dsimp [c]; field_simp
      _ ≤ a * (M * (3 : ℝ) ^ r) := by
        gcongr
        exact (div_le_iff₀ (by norm_num)).2 (by linarith only [hTr'])
  · have hpow : ((3 : ℝ) ^ r) ^ e ≤ X := by
      rw [← hTe]
      exact pow_le_pow_left₀ (by positivity) hrT _
    have hDX : D * X = Real.log (p / M) / 2 := by dsimp [X]; field_simp
    have hT' : T ≤ X := by
      rw [← hTe]
      exact (Real.self_le_rpow_of_one_le hT he₁).trans_eq (Real.rpow_natCast T e)
    have hhalf : X ≤ Real.log (p / M) / 2 := by
      rw [← hDX]
      exact le_mul_of_one_le_left (zero_le_one.trans hX) hD
    have hL : (3 : ℝ) ^ r ≤ Real.exp (Real.log (p / M) / 2) :=
      hrT.trans (hT'.trans (hhalf.trans (by linarith [Real.add_one_le_exp (Real.log (p / M) / 2)])))
    have hexp : Real.exp (-(Real.log (p / M) / 2)) ≤
        Real.exp (-(D * ((3 : ℝ) ^ r) ^ e)) := by
      apply Real.exp_le_exp.mpr
      rw [← hDX, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hpow hD₀.le
    have hidentity :
        M * Real.exp (Real.log (p / M) / 2) = p * Real.exp (-(Real.log (p / M) / 2)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne', mul_assoc,
        ← Real.exp_add, add_halves, Real.exp_log hpM₀]
      field_simp
    have hp₀ : 0 ≤ p := (div_pos_iff_of_pos_right hM).mp hpM₀ |>.le
    exact (mul_le_mul_of_nonneg_left hL hM.le).trans
      (hidentity.le.trans (mul_le_mul_of_nonneg_left hexp hp₀))

end LagrangianIntermittency
