module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import ScalarMultifractal.Paths.Rate.Depth

/-!
# The arithmetic of the recursion for the cells

`sections/12-paths.tex:58-62`: powers of the depth `N` and the factor `3^g` of the gap `g = h + ⌈2 log₃(N+2)⌉` are
absorbed by `3^{δ⌊θN⌋}`, the selection estimate costs a constant at the depth `N₁ ≤ γκ'N/p`, and the constants of one
step.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Paths.Cells

/-- Powers of the depth are absorbed by `3^{δ⌊θN⌋}`. -/
theorem eventually_const_mul_rpow_le {A a δ θ : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hδ : 0 < δ) (hθ : 0 < θ) :
    ∀ᶠ N : ℤ in atTop, A * ((N : ℝ) + 3) ^ a ≤ (3 : ℝ) ^ (δ * (⌊θ * N⌋ : ℤ)) := by
  have h := (Rate.tendsto_const_mul_rpow_mul_three_rpow_neg (A * 3 ^ a * 3 ^ δ) a (mul_pos hδ hθ)).comp
    (tendsto_intCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 0] with N h1 hN
  have hN' : (0 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : ((N : ℝ) + 3) ^ a ≤ 3 ^ a * (1 + N) ^ a := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) ha
  have h3 : (3 : ℝ) ^ (δ * θ * N) * (3 : ℝ) ^ (-(δ * θ * N)) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have h4 : (3 : ℝ) ^ δ * (3 : ℝ) ^ (-δ) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  simp only [Function.comp_apply] at h1
  calc A * ((N : ℝ) + 3) ^ a ≤ A * (3 ^ a * (1 + N) ^ a) := mul_le_mul_of_nonneg_left h2 hA
    _ = (A * 3 ^ a * 3 ^ δ * (1 + N) ^ a * (3 : ℝ) ^ (-(δ * θ * N))) *
          ((3 : ℝ) ^ (δ * θ * N) * (3 : ℝ) ^ (-δ)) := by
        linear_combination (-(A * 3 ^ a * (1 + (N : ℝ)) ^ a * (3 ^ δ * 3 ^ (-δ)))) * h3 -
          A * 3 ^ a * (1 + (N : ℝ)) ^ a * h4
    _ ≤ 1 * ((3 : ℝ) ^ (δ * θ * N) * (3 : ℝ) ^ (-δ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (3 : ℝ) ^ (δ * (θ * N - 1)) := by rw [one_mul, ← Real.rpow_add (by norm_num)]; ring_nf
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (Int.sub_one_lt_floor _).le hδ.le)

/-- `3^g ≤ 3^{h+1} (N+3)^2` for the gap `g = h + ⌈2 log₃(N+2)⌉`. -/
theorem three_rpow_gap_le {H N : ℝ} (hN : 0 ≤ N) :
    (3 : ℝ) ^ (H + (⌈2 * Real.logb 3 (N + 2)⌉ : ℝ)) ≤ (3 : ℝ) ^ (H + 1) * (N + 3) ^ (2 : ℝ) := by
  have h1 : (3 : ℝ) ^ (2 * Real.logb 3 (N + 2)) = (N + 2) ^ (2 : ℝ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  calc _ ≤ (3 : ℝ) ^ (H + 1 + 2 * Real.logb 3 (N + 2)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Int.ceil_lt_add_one (2 * Real.logb 3 (N + 2))])
    _ = (3 : ℝ) ^ (H + 1) * (N + 2) ^ (2 : ℝ) := by rw [Real.rpow_add (by norm_num), h1]
    _ ≤ _ := by gcongr; norm_num

/-- The selection estimate at the outer scale zero, for `ν ≤ b 3^{-γN}` and `N₁ ≤ γκ'N/p`. -/
theorem osc_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {O : Ω → ℝ≥0∞}
    {p κ' Cs s b γ ν N N₁ l W : ℝ} (hW : 0 < W) (hp : 0 < p) (hκ : 0 < κ') (hCs : 0 < Cs) (hs : 0 < s) (hb : 0 < b)
    (hν : 0 < ν) (h : (∫⁻ ω, O ω ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal (Cs * (ν / s) ^ (κ' / p)))
    (hνb : ν ≤ b * (3 : ℝ) ^ (-(γ * N))) (hN₁ : N₁ ≤ γ * κ' / p * N) (hl : l ≤ N₁) :
    ENNReal.ofReal (W * ((3 : ℝ) ^ l) ^ p) * ∫⁻ ω, O ω ^ p ∂P ≤
      ENNReal.ofReal (W * (Cs * (b / s) ^ (κ' / p)) ^ p) := by
  have ha : 0 < κ' / p := div_pos hκ hp
  have h1 : ∫⁻ ω, O ω ^ p ∂P ≤ ENNReal.ofReal ((Cs * (ν / s) ^ (κ' / p)) ^ p) := by
    have := ENNReal.rpow_le_rpow h hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le] at this
  refine (mul_le_mul' le_rfl h1).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hp.le) hW.le)
  have h2 : (ν / s) ^ (κ' / p) ≤ (b / s) ^ (κ' / p) * (3 : ℝ) ^ (-(γ * κ' / p * N)) := by
    calc (ν / s) ^ (κ' / p) ≤ (b / s * (3 : ℝ) ^ (-(γ * N))) ^ (κ' / p) := by
          refine Real.rpow_le_rpow (by positivity) ?_ ha.le
          rw [div_mul_eq_mul_div]; gcongr
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
          congr 2; ring
  calc (3 : ℝ) ^ l * (Cs * (ν / s) ^ (κ' / p))
      ≤ (3 : ℝ) ^ (γ * κ' / p * N) * (Cs * ((b / s) ^ (κ' / p) * (3 : ℝ) ^ (-(γ * κ' / p * N)))) := by
        gcongr
        · norm_num
        · exact hl.trans hN₁
    _ = Cs * (b / s) ^ (κ' / p) * ((3 : ℝ) ^ (γ * κ' / p * N) * (3 : ℝ) ^ (-(γ * κ' / p * N))) := by ring
    _ = _ := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]

/-- The constants of the step: with `B ≥ 1` and `A T ≤ 3^{(y-a)N₁}`, `A = d^p (C_w 2^p (C_o + D) + C_w)`. -/
theorem step_constants_le {d : ℕ} (hd : 0 < d) {p Cw Co D T B a y J N₁ : ℝ} (hCw : 0 < Cw) (hCo : 0 < Co)
    (hD : 0 ≤ D) (hT : 1 ≤ T) (hB : 1 ≤ B) (ha : 0 ≤ a) (hJ : J ≤ N₁) (hN₁ : 0 ≤ N₁)
    (h : (d : ℝ) ^ p * (Cw * 2 ^ p * (Co + D) + Cw) * T ≤ (3 : ℝ) ^ ((y - a) * N₁)) :
    ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ _a : Fin d, (ENNReal.ofReal (Cw * T) * ENNReal.ofReal B *
      (ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal Co * ENNReal.ofReal ((3 : ℝ) ^ (a * J)) + ENNReal.ofReal D)) +
        ENNReal.ofReal Cw) ≤ ENNReal.ofReal (B * (3 : ℝ) ^ (y * N₁)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hB0 : 0 < B := by linarith
  have hT0 : 0 < T := by linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCo.le, ← ENNReal.ofReal_add (by positivity) hD,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) hCw.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set E : ℝ := (3 : ℝ) ^ (a * N₁) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow (by norm_num) (by positivity)
  have hJE : (3 : ℝ) ^ (a * J) ≤ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have h1 : Cw * T * B * (2 ^ p * (Co * (3 : ℝ) ^ (a * J) + D)) + Cw ≤
      B * E * ((Cw * 2 ^ p * (Co + D) + Cw) * T) := by
    have h2 : Co * (3 : ℝ) ^ (a * J) + D ≤ (Co + D) * E := by
      nlinarith only [mul_le_mul_of_nonneg_left hJE hCo.le, mul_le_mul_of_nonneg_left hE1 hD]
    have h3 : 1 ≤ B * E * T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hE1) hT
    calc _ ≤ Cw * T * B * (2 ^ p * ((Co + D) * E)) + Cw * (B * E * T) := by
          gcongr
          exact le_mul_of_one_le_right hCw.le h3
      _ = _ := by ring
  have e1 : (d : ℝ) ^ (p - 1) * d = (d : ℝ) ^ p := by rw [Real.rpow_sub_one hd0.ne', div_mul_cancel₀ _ hd0.ne']
  calc (d : ℝ) ^ (p - 1) * (d * (Cw * T * B * (2 ^ p * (Co * (3 : ℝ) ^ (a * J) + D)) + Cw))
      = (d : ℝ) ^ p * (Cw * T * B * (2 ^ p * (Co * (3 : ℝ) ^ (a * J) + D)) + Cw) := by rw [← e1]; ring
    _ ≤ (d : ℝ) ^ p * (B * E * ((Cw * 2 ^ p * (Co + D) + Cw) * T)) := by gcongr
    _ = B * E * ((d : ℝ) ^ p * (Cw * 2 ^ p * (Co + D) + Cw) * T) := by ring
    _ ≤ B * E * (3 : ℝ) ^ ((y - a) * N₁) := by gcongr
    _ = _ := by rw [hE, mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf

end ScalarMultifractal.Paths.Cells
