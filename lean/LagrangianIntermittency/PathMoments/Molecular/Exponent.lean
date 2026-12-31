module

public import LagrangianIntermittency.Frozen.Defs.heightError
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The exponents in the molecular regime (`sections/09-path.tex:154-157`)

From `t ≥ H ≥ t (1 − C_mol/h)`, `B_R(H) ≤ (1 + C_mol) H` and `2 γ A_d(p) log 3 ≤ 1`:
`A H ± E_p` lies between `γ A (m − n) log 3 (1 ∓ C'/h)` (up to `−1` below), `C' = C_mol + C (1 + C_mol)`,
whence the bounds `e.A.mol` for `3^{−np} S^L_p`, with `e^{−1} ≥ e^{−p/2}`. -/

public section

namespace LagrangianIntermittency.PathMoments

/-- Upper half: `e^{A H + E_p} ≤ 3^{γ A (m−n) (1 + C/h)}` for `C ≥ C_mol + C₀ (1 + C_mol)`. -/
theorem ljmol_exp_upper {A γ h Cm C₀ C H : ℝ} {m n : ℤ} (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hh : 0 < h)
    (hCm : 0 ≤ Cm) (hC₀ : 0 ≤ C₀) (hC : Cm + C₀ * (1 + Cm) ≤ C) (hnm : n + 2 ≤ m)
    (hH : H ≤ γ * ((m : ℝ) - n - 2) * Real.log 3) :
    Real.exp (A * H + C₀ / h * A * heightError Cm H) ≤
      (3 : ℝ) ^ (γ * A * ((m : ℝ) - n) * (1 + 1 * C / h)) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hB : heightError Cm H ≤ (1 + Cm) * H := min_le_left _ _
  have hE : C₀ / h * A * heightError Cm H ≤ C₀ / h * A * ((1 + Cm) * H) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have hmn : (n : ℝ) + 2 ≤ m := by exact_mod_cast hnm
  have hC' : 0 ≤ Cm + C₀ * (1 + Cm) := by positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine Real.exp_le_exp.2 ?_
  have h1 : A * H + C₀ / h * A * ((1 + Cm) * H) =
      A * H * (1 + C₀ * (1 + Cm) / h) := by field_simp
  have h2 : A * H * (1 + C₀ * (1 + Cm) / h) ≤
      A * (γ * ((m : ℝ) - n - 2) * Real.log 3) * (1 + (Cm + C₀ * (1 + Cm)) / h) := by
    have : 0 ≤ C₀ * (1 + Cm) / h := by positivity
    have h3 : 1 + C₀ * (1 + Cm) / h ≤ 1 + (Cm + C₀ * (1 + Cm)) / h := by
      have : 0 ≤ Cm / h := by positivity
      rw [add_div]; linarith
    have h0 : 0 ≤ 1 + C₀ * (1 + Cm) / h := by positivity
    have h00 : 0 ≤ A * (γ * ((m : ℝ) - n - 2) * Real.log 3) :=
      mul_nonneg hA (mul_nonneg (mul_nonneg hγ (by linarith)) hl3.le)
    calc A * H * (1 + C₀ * (1 + Cm) / h) ≤ A * (γ * ((m : ℝ) - n - 2) * Real.log 3) *
          (1 + C₀ * (1 + Cm) / h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hA) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h00
  have h4 : A * (γ * ((m : ℝ) - n - 2) * Real.log 3) * (1 + (Cm + C₀ * (1 + Cm)) / h) ≤
      Real.log 3 * (γ * A * ((m : ℝ) - n) * (1 + 1 * C / h)) := by
    have h5 : (1 + (Cm + C₀ * (1 + Cm)) / h) ≤ 1 + 1 * C / h := by gcongr; linarith
    have h6 : 0 ≤ 1 + (Cm + C₀ * (1 + Cm)) / h := by positivity
    calc A * (γ * ((m : ℝ) - n - 2) * Real.log 3) * (1 + (Cm + C₀ * (1 + Cm)) / h)
        ≤ A * (γ * ((m : ℝ) - n) * Real.log 3) * (1 + (Cm + C₀ * (1 + Cm)) / h) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) h6
          nlinarith [mul_nonneg hγ hl3.le]
      _ ≤ A * (γ * ((m : ℝ) - n) * Real.log 3) * (1 + 1 * C / h) :=
          mul_le_mul_of_nonneg_left h5
            (mul_nonneg hA (mul_nonneg (mul_nonneg hγ (by linarith)) hl3.le))
      _ = _ := by ring
  linarith

/-- Lower half: `(c e^{−1/2})^p 3^{γ A (m−n) (1 − C/h)} ≤ c^p e^{A H − E_p}` for `p ≥ 2`,
`2 γ A log 3 ≤ 1`, `t (1 − C_mol/h) ≤ H ≤ t` and `C ≥ C_mol + C₀ (1 + C_mol)`. -/
theorem ljmol_exp_lower {A γ h Cm C₀ C H c p : ℝ} {m n : ℤ} (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hh : 0 < h)
    (hCm : 0 ≤ Cm) (hC₀ : 0 ≤ C₀) (hC : Cm + C₀ * (1 + Cm) ≤ C) (hnm : n + 2 ≤ m) (hc : 0 ≤ c)
    (hp : 2 ≤ p) (hAs : 2 * γ * A * Real.log 3 ≤ 1)
    (hH : H ≤ γ * ((m : ℝ) - n - 2) * Real.log 3)
    (hHl : γ * ((m : ℝ) - n - 2) * Real.log 3 * (1 - Cm / h) ≤ H) :
    (c * Real.exp (-1 / 2)) ^ p * (3 : ℝ) ^ (γ * A * ((m : ℝ) - n) * (1 + -1 * C / h)) ≤
      c ^ p * Real.exp (A * H - C₀ / h * A * heightError Cm H) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hB : heightError Cm H ≤ (1 + Cm) * H := min_le_left _ _
  have hmn : (n : ℝ) + 2 ≤ m := by exact_mod_cast hnm
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.mul_rpow hc (Real.exp_pos _).le,
    ← Real.exp_mul, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hc _)
  set t := γ * ((m : ℝ) - n - 2) * Real.log 3 with ht
  have ht0 : 0 ≤ t := by rw [ht]; exact mul_nonneg (mul_nonneg hγ (by linarith)) hl3.le
  have hE : C₀ / h * A * heightError Cm H ≤ C₀ / h * A * ((1 + Cm) * t) :=
    mul_le_mul_of_nonneg_left (hB.trans (by gcongr)) (by positivity)
  have hCh : 0 ≤ C₀ * (1 + Cm) / h := by positivity
  have h1 : A * H - C₀ / h * A * ((1 + Cm) * t) ≥ A * (t * (1 - (Cm + C₀ * (1 + Cm)) / h)) := by
    have : A * (t * (1 - Cm / h)) ≤ A * H := mul_le_mul_of_nonneg_left hHl hA
    have e : A * (t * (1 - (Cm + C₀ * (1 + Cm)) / h)) =
        A * (t * (1 - Cm / h)) - C₀ / h * A * ((1 + Cm) * t) := by
      field_simp; ring
    linarith
  have hC1 : 0 ≤ (C - (Cm + C₀ * (1 + Cm))) / h := by
    apply div_nonneg <;> linarith
  have h2 : γ * A * ((m : ℝ) - n) * (1 + -1 * C / h) ≤
      γ * A * ((m : ℝ) - n) * (1 - (Cm + C₀ * (1 + Cm)) / h) := by
    have : 1 + -1 * C / h ≤ 1 - (Cm + C₀ * (1 + Cm)) / h := by
      have e : (C - (Cm + C₀ * (1 + Cm))) / h = C / h - (Cm + C₀ * (1 + Cm)) / h := sub_div _ _ _
      have e2 : -1 * C / h = -(C / h) := by ring
      linarith
    exact mul_le_mul_of_nonneg_left this
      (mul_nonneg (mul_nonneg hγ hA) (by linarith))
  have h3 : Real.log 3 * (γ * A * ((m : ℝ) - n) * (1 - (Cm + C₀ * (1 + Cm)) / h)) =
      A * (t * (1 - (Cm + C₀ * (1 + Cm)) / h)) +
        2 * γ * A * Real.log 3 * (1 - (Cm + C₀ * (1 + Cm)) / h) := by
    rw [ht]; ring
  have h4 : 2 * γ * A * Real.log 3 * (1 - (Cm + C₀ * (1 + Cm)) / h) ≤ 1 := by
    have : 0 ≤ (Cm + C₀ * (1 + Cm)) / h := by positivity
    have h0 : 0 ≤ 2 * γ * A * Real.log 3 := by positivity
    nlinarith
  have h5 : Real.log 3 * (γ * A * ((m : ℝ) - n) * (1 + -1 * C / h)) ≤
      Real.log 3 * (γ * A * ((m : ℝ) - n) * (1 - (Cm + C₀ * (1 + Cm)) / h)) :=
    mul_le_mul_of_nonneg_left h2 hl3.le
  have e : -1 / 2 * p = -(p / 2) := by ring
  rw [e]
  linarith

end LagrangianIntermittency.PathMoments
