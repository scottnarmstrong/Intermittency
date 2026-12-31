module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Joining, Step 1: the last term of (e.ex.window) (08:222)

`(K 3^N)^p (2 exp(-c_sg 3^{2(1-γ)g}) + 3 C e^{-(p+1)(log 3)(N+2)}) ≤ C_{p}` if `3^g ≥ (N+2)²` and `γ ≤ 1/4`
(`exjwin_tail_arith`): `3^{2(1-γ)g} ≥ (N+2)³`, and `a x - c x³ ≤ a (1 + a/c)` for `x ≥ 0`.
-/

public section

namespace IntermittentField

theorem exjwin_tail_arith {csg γ p K Cev g N : ℝ} (hcsg : 0 < csg) (hγ : γ ≤ 1 / 4) (hp : 0 ≤ p)
    (hK : 0 ≤ K) (hC : 0 ≤ Cev) (hN : 0 ≤ N) (hg : 2 * Real.logb 3 (N + 2) ≤ g) :
    (K * (3 : ℝ) ^ N) ^ p * (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * g))) +
      3 * Cev * Real.exp (-((p + 1) * Real.log 3 * (N + 2)))) ≤
      K ^ p * (2 * Real.exp (p * Real.log 3 * (1 + p * Real.log 3 / csg)) + 3 * Cev) := by
  set x : ℝ := N + 2 with hx
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set a : ℝ := p * Real.log 3 with ha
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ a := by positivity
  have h3N : (K * (3 : ℝ) ^ N) ^ p = K ^ p * Real.exp (a * N) := by
    rw [Real.mul_rpow hK (by positivity), ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3) (N * p)]
    congr 2
    rw [ha]; ring
  have hxg : x ^ 2 ≤ (3 : ℝ) ^ g := by
    calc x ^ 2 = ((3 : ℝ) ^ Real.logb 3 x) ^ 2 := by rw [Real.rpow_logb (by norm_num) (by norm_num) hx0]
      _ = (3 : ℝ) ^ (2 * Real.logb 3 x) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hg
  have hg0 : 0 ≤ g := (mul_nonneg zero_le_two (Real.logb_nonneg (by norm_num) (by linarith))).trans hg
  have hx3 : x ^ 3 ≤ (3 : ℝ) ^ (2 * (1 - γ) * g) := by
    calc x ^ 3 = (x ^ 2) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ ((3 : ℝ) ^ g) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hxg (by norm_num)
      _ = (3 : ℝ) ^ (3 / 2 * g) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hg0, hγ])
  have hmax : a * x - csg * x ^ 3 ≤ a * (1 + a / csg) := by
    by_cases hc : x ≤ 1 + a / csg
    · nlinarith only [mul_le_mul_of_nonneg_left hc ha0, pow_nonneg hx0.le 3, hcsg]
    · have h1 : 1 + a / csg < x := not_le.1 hc
      have hx1 : 1 ≤ x := by linarith
      have h2 : a / csg ≤ x := by linarith
      have h3 : a ≤ csg * x := by rwa [div_le_iff₀ hcsg, mul_comm] at h2
      have h4 : x ≤ x ^ 2 := by nlinarith only [hx1]
      have : csg * x * x ≤ csg * x ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left h4 (mul_nonneg hcsg.le hx0.le)]
      nlinarith only [mul_le_mul_of_nonneg_right h3 hx0.le, this, mul_nonneg ha0 (by positivity : (0 : ℝ) ≤ 1 + a / csg)]
  have e1 : Real.exp (a * N) * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * g))) ≤ Real.exp (a * (1 + a / csg)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith only [hmax, mul_le_mul_of_nonneg_left hx3 hcsg.le, hx, ha0]
  have e2 : Real.exp (a * N) * Real.exp (-((p + 1) * Real.log 3 * (N + 2))) ≤ 1 := by
    rw [← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    rw [ha]
    nlinarith only [mul_nonneg hp hl3.le, mul_nonneg hl3.le hN, hl3]
  rw [h3N, mul_assoc, mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc Real.exp (a * N) * (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * g)))) +
        Real.exp (a * N) * (3 * Cev * Real.exp (-((p + 1) * Real.log 3 * (N + 2))))
      = 2 * (Real.exp (a * N) * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * g)))) +
        3 * Cev * (Real.exp (a * N) * Real.exp (-((p + 1) * Real.log 3 * (N + 2)))) := by ring
    _ ≤ 2 * Real.exp (a * (1 + a / csg)) + 3 * Cev * 1 := add_le_add (by gcongr) (by gcongr)
    _ = _ := by rw [mul_one]

theorem exjwin_A_eq {Cdet Cev t Cpg e p : ℝ} (hCdet : 0 ≤ Cdet) (hCev : 0 ≤ Cev) (ht : 0 ≤ 1 + t)
    (hp : 0 ≤ p) :
    ENNReal.ofReal (Cdet * (Cev * (1 + t) ^ 6) ^ 5 * (3 : ℝ) ^ e) ^ p * ENNReal.ofReal Cpg =
      ENNReal.ofReal ((Cdet * Cev ^ 5) ^ p * Cpg * ((1 + t) ^ (30 * p) * (3 : ℝ) ^ (e * p))) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : Cdet * (Cev * (1 + t) ^ 6) ^ 5 * (3 : ℝ) ^ e = (Cdet * Cev ^ 5) * (1 + t) ^ (30 : ℕ) * (3 : ℝ) ^ e := by
    ring
  rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (1 + t) 30, ← Real.rpow_mul ht, ← Real.rpow_mul (by norm_num)]
  push_cast
  ring

end IntermittentField
