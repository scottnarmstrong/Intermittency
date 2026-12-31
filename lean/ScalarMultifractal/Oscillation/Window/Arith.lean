module

public import IntermittentField.Exponents.Joining.WindowB.Arith

/-!
# The constants of the mixed estimate

`sections/06-pressure.tex:115-119` (proof of Proposition 6.5(a), Step 2): with `g = h + ⌈2 log₃(9m + 10)⌉`, the factor
`3^{(d+γ)g/2}` of the chain is at most a power `d + γ` of `m + 3` (`rpow_shift_le`), and the exceptional event
contributes at most `(C 3^{-2m})^p` (`mixed_tail_le`).
-/

public section

open IntermittentField

namespace ScalarMultifractal.Oscillation.Window

/-- `3^{e g/2} ≤ (3^{h+1})^{e/2} (9 (m+3))^e` for `g = h + ⌈2 log₃(9m + 10)⌉`. -/
theorem rpow_shift_le {e : ℝ} (he : 0 ≤ e) (h m : ℕ) {g : ℤ} (hg : g = h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉) :
    (3 : ℝ) ^ (e * g / 2) ≤ (3 : ℝ) ^ (((h : ℝ) + 1) * (e / 2)) * (9 * ((m : ℝ) + 3)) ^ e := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx : (0 : ℝ) < 9 * m + 10 := by positivity
  have h1 : (g : ℝ) ≤ h + 1 + 2 * Real.logb 3 (9 * (m : ℝ) + 10) := by
    rw [hg]
    push_cast
    linarith only [(Int.ceil_lt_add_one (2 * Real.logb 3 (9 * (m : ℝ) + 10))).le]
  calc (3 : ℝ) ^ (e * g / 2)
      ≤ (3 : ℝ) ^ (((h : ℝ) + 1) * (e / 2) + Real.logb 3 (9 * (m : ℝ) + 10) * e) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ e / 2 by positivity)
        linarith only [this]
    _ = (3 : ℝ) ^ (((h : ℝ) + 1) * (e / 2)) * (9 * (m : ℝ) + 10) ^ e := by
        rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num) (Real.logb 3 _),
          Real.rpow_logb (by norm_num) (by norm_num) hx]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le ?_ he) (by positivity)
        linarith only

/-- The factor of the main term: polynomial in `m`, with a constant that depends on `P ≥ p`. -/
theorem mixed_main_le {D Cdet Cev κ e p P q : ℝ} (hD : 1 ≤ D) (hCdet : 0 ≤ Cdet) (hCev : 0 ≤ Cev) (hκ : 0 ≤ κ)
    (he : 0 ≤ e) (hp : 0 ≤ p) (hpP : p ≤ P) (hq : 0 ≤ q) (hq1 : q ≤ 1) (h m : ℕ) {g : ℤ}
    (hg : g = h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉) :
    D ^ p * (Cdet * (Cev * (1 + (9 * (m : ℝ) + 10)) ^ 6) ^ 5 * (3 : ℝ) ^ (e * g / 2)) ^ p * κ ^ q ≤
      D ^ P * max 1 (Cdet * Cev ^ 5 * 9 ^ 30 * ((3 : ℝ) ^ (((h : ℝ) + 1) * (e / 2)) * 9 ^ e)) ^ P * max 1 κ *
        ((m : ℝ) + 3) ^ ((30 + e) * p) := by
  have hx : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  set R : ℝ := Cdet * Cev ^ 5 * 9 ^ 30 * ((3 : ℝ) ^ (((h : ℝ) + 1) * (e / 2)) * 9 ^ e) with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 : Cdet * (Cev * (1 + (9 * (m : ℝ) + 10)) ^ 6) ^ 5 * (3 : ℝ) ^ (e * g / 2) ≤ R * ((m : ℝ) + 3) ^ (30 + e) := by
    calc Cdet * (Cev * (1 + (9 * (m : ℝ) + 10)) ^ 6) ^ 5 * (3 : ℝ) ^ (e * g / 2)
        ≤ Cdet * (Cev * (9 * ((m : ℝ) + 3)) ^ 6) ^ 5 *
          ((3 : ℝ) ^ (((h : ℝ) + 1) * (e / 2)) * (9 * ((m : ℝ) + 3)) ^ e) := by
          have h2 : 1 + (9 * (m : ℝ) + 10) ≤ 9 * ((m : ℝ) + 3) := by linarith only
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h2 6) hCev) 5) hCdet) (rpow_shift_le he h m hg)
            (by positivity) (by positivity)
      _ = R * ((m : ℝ) + 3) ^ (30 + e) := by
          rw [Real.rpow_add hx, Real.mul_rpow (by norm_num) hx.le, hR,
            show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  have h3 : (R * ((m : ℝ) + 3) ^ (30 + e)) ^ p = R ^ p * ((m : ℝ) + 3) ^ ((30 + e) * p) := by
    rw [Real.mul_rpow hR0 (by positivity), ← Real.rpow_mul hx.le]
  have h4 : R ^ p ≤ max 1 R ^ P := (Real.rpow_le_rpow hR0 (le_max_right _ _) hp).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hpP)
  have h5 : κ ^ q ≤ max 1 κ := (Real.rpow_le_rpow hκ (le_max_right 1 _) hq).trans
    ((Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hq1).trans_eq (Real.rpow_one _))
  calc _ ≤ D ^ P * (max 1 R ^ P * ((m : ℝ) + 3) ^ ((30 + e) * p)) * max 1 κ := by
        refine mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD hpP) ?_ (by positivity) (by positivity))
          h5 (by positivity) (by positivity)
        exact (Real.rpow_le_rpow (by positivity) h1 hp).trans
          (h3.trans_le (mul_le_mul_of_nonneg_right h4 (by positivity)))
    _ = _ := by ring

/-- The exceptional event: the crude bound `(K 3^{m+j})^p`, `j ≤ 8m`, times its probability is at most `(C 3^{-2m})^p`. -/
theorem mixed_tail_le {csg γ K Cev D p P : ℝ} (hcsg : 0 < csg) (hγ : γ ≤ 1 / 4) (hK : 0 ≤ K) (hCev : 0 ≤ Cev)
    (hD : 1 ≤ D) (hp : 1 ≤ p) (hpP : p ≤ P) {h m j : ℕ} (hj : j ≤ 8 * m) {g : ℤ}
    (hg : g = h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉) :
    (K * (3 : ℝ) ^ (m + j)) ^ p * (D * (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) +
        3 * Cev * Real.exp (-((2 * P + 1) * Real.log 3 * (9 * (m : ℝ) + 10)))) ≤
      (K * max 1 (D * (2 * Real.exp (2 * P * Real.log 3 * (1 + 2 * P * Real.log 3 / csg)) + 3 * Cev)) *
        (3 : ℝ) ^ (-(2 * (m : ℝ)))) ^ p := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set W : ℝ := D * (2 * Real.exp (2 * P * Real.log 3 * (1 + 2 * P * Real.log 3 / csg)) + 3 * Cev) with hW
  set E₁ : ℝ := 2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ)))) with hE₁
  have hE₁0 : 0 ≤ E₁ := by positivity
  have hg' : 2 * Real.logb 3 (9 * (m : ℝ) + 8 + 2) ≤ g := by
    rw [show 9 * (m : ℝ) + 8 + 2 = 9 * m + 10 by ring, hg]
    push_cast
    linarith only [Int.le_ceil (2 * Real.logb 3 (9 * (m : ℝ) + 10)), (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have h1 := exjwin_tail_arith (K := 1) (p := 2 * p) (N := 9 * (m : ℝ) + 8) hcsg hγ (by linarith) zero_le_one hCev
    (by positivity) hg'
  rw [one_mul, Real.one_rpow, one_mul, show 9 * (m : ℝ) + 8 + 2 = 9 * m + 10 by ring, ← hE₁] at h1
  set E₂ : ℝ := 3 * Cev * Real.exp (-((2 * p + 1) * Real.log 3 * (9 * (m : ℝ) + 10))) with hE₂
  have hE₂0 : 0 ≤ E₂ := by positivity
  have h2 : 3 * Cev * Real.exp (-((2 * P + 1) * Real.log 3 * (9 * (m : ℝ) + 10))) ≤ E₂ := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    gcongr
  have h3 : 2 * Real.exp (2 * p * Real.log 3 * (1 + 2 * p * Real.log 3 / csg)) ≤
      2 * Real.exp (2 * P * Real.log 3 * (1 + 2 * P * Real.log 3 / csg)) := by
    have hp0 : 0 ≤ p := by linarith
    have hP0 : 0 ≤ P := by linarith
    have : 0 ≤ 2 * P * Real.log 3 := by positivity
    gcongr
  -- the powers of `3`
  have h4 : ((3 : ℝ) ^ (m + j)) ^ p * (3 : ℝ) ^ (2 * (m : ℝ) * p) ≤ ((3 : ℝ) ^ (9 * (m : ℝ) + 8)) ^ (2 * p) := by
    have hj' : (j : ℝ) ≤ 8 * m := by exact_mod_cast hj
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have := mul_le_mul_of_nonneg_right (show (m : ℝ) + j + 2 * m ≤ (9 * m + 8) * 2 by linarith only [hj', hm])
      (show 0 ≤ p by linarith)
    linarith only [this]
  have h5 : ((3 : ℝ) ^ (m + j)) ^ p * (3 : ℝ) ^ (2 * (m : ℝ) * p) * (D * E₁ + E₂) ≤ W := by
    calc _ ≤ ((3 : ℝ) ^ (9 * (m : ℝ) + 8)) ^ (2 * p) * (D * (E₁ + E₂)) := by
          refine mul_le_mul h4 ?_ (by positivity) (by positivity)
          rw [mul_add]
          exact add_le_add le_rfl (le_mul_of_one_le_left hE₂0 hD)
      _ = D * (((3 : ℝ) ^ (9 * (m : ℝ) + 8)) ^ (2 * p) * (E₁ + E₂)) := by ring
      _ ≤ W := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h3 le_rfl)) (by linarith)
  have h6 : W ≤ max 1 W ^ p :=
    (le_max_right 1 W).trans (Real.self_le_rpow_of_one_le (le_max_left _ _) hp)
  have h7 : (3 : ℝ) ^ (2 * (m : ℝ) * p) * (3 : ℝ) ^ (-(2 * (m : ℝ)) * p) = 1 := by
    rw [← Real.rpow_add (by norm_num), show 2 * (m : ℝ) * p + -(2 * (m : ℝ)) * p = 0 by ring, Real.rpow_zero]
  rw [Real.mul_rpow hK (by positivity), Real.mul_rpow (x := K * max 1 W) (by positivity) (by positivity),
    Real.mul_rpow hK (by positivity), ← Real.rpow_mul (by norm_num) (-(2 * (m : ℝ)))]
  calc K ^ p * ((3 : ℝ) ^ (m + j)) ^ p * (D * E₁ +
        3 * Cev * Real.exp (-((2 * P + 1) * Real.log 3 * (9 * (m : ℝ) + 10))))
      ≤ K ^ p * ((3 : ℝ) ^ (m + j)) ^ p * (D * E₁ + E₂) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)
    _ = K ^ p * (((3 : ℝ) ^ (m + j)) ^ p * (3 : ℝ) ^ (2 * (m : ℝ) * p) * (D * E₁ + E₂)) *
          (3 : ℝ) ^ (-(2 * (m : ℝ)) * p) := by
        linear_combination (-(K ^ p * ((3 : ℝ) ^ (m + j)) ^ p * (D * E₁ + E₂))) * h7
    _ ≤ K ^ p * max 1 W ^ p * (3 : ℝ) ^ (-(2 * (m : ℝ)) * p) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)) (by positivity)

end ScalarMultifractal.Oscillation.Window
