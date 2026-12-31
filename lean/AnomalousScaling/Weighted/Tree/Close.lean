module

public import AnomalousScaling.Weighted.Weights.Bounds
import AnomalousScaling.Weighted.Tree.Contraction
import AnomalousScaling.Weighted.Tree.RecursionMoments
import Mathlib.Tactic.FieldSimp

/-!
# Closing the weighted recursion

The affine and child coefficients in AZ, `sections/08-weighted.tex:620–628`,
are collected into the scalar contraction and the estimate is raised to
the (p)-th power.
-/

public section

open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- Apply the scalar contraction to the sum of the affine and child bounds. -/
theorem tree_recursion_close_of_budgets {Ctr Csl χ Ch ε ς γ csg θ₀ θ₁ qh p x K₀ B₀ : ℝ}
    (hCtr : 0 < Ctr) (hsl : 0 ≤ Csl) (h8 : 8 * Csl ≤ Ctr)
    (hχ : 0 ≤ χ) (hCh : 1 ≤ Ch) (hε : 0 ≤ ε) (hς : 0 ≤ ς) (hς₁ : ς ≤ 1) (hγ : 0 ≤ γ)
    (hcsg : 0 ≤ csg) (hθ₁ : 0 < θ₁) (hq : 0 < qh) (hq₄ : qh ≤ 1 / 4)
    (hθ₀ : θ₀ = θ₁ / (2 * qh)) (hp : 1 ≤ p)
    (hK : 1 ≤ K₀) (hKB : 2 * B₀ ≤ 4 * K₀) (hB₀ : (9 : ℝ) ^ (1 / p) ≤ B₀)
    (hΓ₀ : Csl * χ * (ς + 2 * γ) + 2 * ε + 4 * γ ≤ 1 / 4)
    (hsmall : 1 / 8 + B₀ * (Csl * χ * (ς + 2 * γ) + 2 * ε + 4 * γ) ≤ 1)
    (hLarge : 4 * (4 * (1 + Csl * χ + K₀ * Ch)) ^ (3 * p) ≤ Real.exp ((csg / 128) * θ₁ ^ 2 / 2))
    (t R X P : ℝ≥0∞) :
    let CΦ := (4 * (1 + Csl * χ + K₀ * Ch))
    let B := ENNReal.ofReal (phiBarWeight csg θ₀ θ₁ CΦ p x)
    let Υ := ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * B) ^ (1 / p)
    let Mroot := R ^ (1 / p)
    let K := ENNReal.ofReal Ctr * Mroot * Υ
    let I₀ : ℝ≥0∞ := if θ₀ < x then 1 else 0
    let I₁ : ℝ≥0∞ := if θ₁ < x then 1 else 0
    let ςE := ENNReal.ofReal ς
    let ChE := ENNReal.ofReal Ch
    let q₁ := ENNReal.ofReal (γ / Ch)
    let q₂ := ENNReal.ofReal γ
    P ^ (1 / p) ≤
      ENNReal.ofReal Csl *
        ((Mroot + ENNReal.ofReal χ * K * (ςE + (1 + ςE) * (q₁ + I₀))) * t * X ^ (1 / p)) +
      ((ENNReal.ofReal ε + ChE * I₁) * ((1 + ςE) * 1 * K * t * X ^ (1 / p)) +
        ChE * ((1 + ςE) * q₁ * K * t * X ^ (1 / p)) +
        1 * ((1 + ςE) * q₂ * K * t * X ^ (1 / p))) →
    P ≤ (ENNReal.ofReal Ctr * t) ^ p * R * X * ENNReal.ofReal (phiWeight csg θ₁ CΦ p x) := by
  intro CΦ B Υ Mroot K I₀ I₁ ςE ChE q₁ q₂ hP
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpi : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hCh0 : 0 < Ch := zero_lt_one.trans_le hCh
  let i₀ : ℝ := if θ₀ < x then 1 else 0
  let i₁ : ℝ := if θ₁ < x then 1 else 0
  have hi₀ : 0 ≤ i₀ := by dsimp only [i₀]; split_ifs <;> norm_num
  have hi₁ : 0 ≤ i₁ := by dsimp only [i₁]; split_ifs <;> norm_num
  have hI₀ : I₀ = ENNReal.ofReal i₀ := by
    dsimp only [I₀, i₀]; split_ifs <;> simp only [ENNReal.ofReal_one, ENNReal.ofReal_zero]
  have hI₁ : I₁ = ENNReal.ofReal i₁ := by
    dsimp only [I₁, i₁]; split_ifs <;> simp only [ENNReal.ofReal_one, ENNReal.ofReal_zero]
  have hB : 0 ≤ phiBarWeight csg θ₀ θ₁ CΦ p x := by
    unfold phiBarWeight psiWeight
    split_ifs <;> positivity
  let U := (Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) ^ (1 / p)
  have hU : 0 ≤ U := Real.rpow_nonneg (by positivity) _
  have hUcast : ENNReal.ofReal U = Υ := by
    dsimp only [U]
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤
      Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) hpi,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ENNReal.ofReal_ofNat]
  let α := 1 + χ * (Ctr * U) * (ς + (1 + ς) * (γ / Ch + i₀))
  let β := (1 + ς) * (Ctr * U)
  let G := Csl * α + (ε + Ch * i₁) * β + Ch * (γ / Ch * β) + γ * β
  let Vroot := Mroot * t * X ^ (1 / p)
  have hJ : P ^ (1 / p) ≤ ENNReal.ofReal G * Vroot := by
    refine hP.trans_eq ?_
    rw [hI₀, hI₁]
    dsimp only [K, ςE, ChE, q₁, q₂, G, α, β, Vroot]
    rw [← hUcast]
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_one]
    ring
  let Γ₀ := Csl * χ * (ς + 2 * γ) + 2 * ε + 4 * γ
  have hscalar := tree_recursion_sum_coeff_le hCtr hsl h8 hχ hCh hε hς hς₁ hγ hU hi₀ hi₁
  have hG : G ≤ Ctr * (1 / 8 + U * (Γ₀ + 2 * Csl * χ * i₀ + 2 * Ch * i₁)) := by
    refine (mul_le_mul_of_nonneg_left hscalar hCtr.le).trans' (le_of_eq ?_)
    dsimp only [G, α, β]
    field_simp [hCtr.ne']
    ring
  have hContr := tree_coefficient_le_of_budgets (θ₀ := θ₀) (x := x)
    hcsg hθ₁ hq hq₄ hθ₀ hp hsl hχ hCh0.le hΓ₀ hK hKB hB₀ hsmall hLarge
  have hContr' : 1 / 8 + U * (Γ₀ + 2 * Csl * χ * i₀ + 2 * Ch * i₁) ≤
      phiWeight csg θ₁ CΦ p x ^ (1 / p) := by
    simpa only [i₀, i₁, U, mul_ite, mul_one, mul_zero] using hContr
  have hΦ0 : 0 ≤ phiWeight csg θ₁ CΦ p x := by
    unfold phiWeight psiWeight
    split_ifs <;> positivity
  have H := hG.trans (mul_le_mul_of_nonneg_left hContr' hCtr.le)
  have H' := ENNReal.ofReal_le_ofReal H
  rw [ENNReal.ofReal_mul hCtr.le, ← ENNReal.ofReal_rpow_of_nonneg hΦ0 hpi] at H'
  have hFinal := ENNReal.rpow_le_rpow (hJ.trans (mul_le_mul_left H' Vroot)) hp0.le
  simp only [Vroot, Mroot, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div,
    ENNReal.rpow_inv_rpow hp0.ne'] at hFinal
  exact hFinal.trans_eq (by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; ac_rfl)

/-- Apply the scalar contraction with AZ's order-two budgets. -/
theorem tree_recursion_close {Ctr Csl χ Ch ε ς γ csg θ₀ θ₁ qh p x : ℝ}
    (hCtr : 0 < Ctr) (hsl : 0 ≤ Csl) (h8 : 8 * Csl ≤ Ctr)
    (hχ : 0 ≤ χ) (hCh : 1 ≤ Ch) (hε : 0 ≤ ε) (hς : 0 ≤ ς) (hς₁ : ς ≤ 1) (hγ : 0 ≤ γ)
    (hcsg : 0 ≤ csg) (hθ₁ : 0 < θ₁) (hq : 0 < qh) (hq₄ : qh ≤ 1 / 4)
    (hθ₀ : θ₀ = θ₁ / (2 * qh)) (hp : 2 ≤ p)
    (hΓ₀ : Csl * χ * (ς + 2 * γ) + 2 * ε + 4 * γ ≤ 1 / 4)
    (hLarge : 4 * phiCoefficient Csl χ Ch ^ (3 * p) ≤ Real.exp ((csg / 128) * θ₁ ^ 2 / 2))
    (t R X P : ℝ≥0∞) :
    let CΦ := phiCoefficient Csl χ Ch
    let B := ENNReal.ofReal (phiBarWeight csg θ₀ θ₁ CΦ p x)
    let Υ := ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * B) ^ (1 / p)
    let Mroot := R ^ (1 / p)
    let K := ENNReal.ofReal Ctr * Mroot * Υ
    let I₀ : ℝ≥0∞ := if θ₀ < x then 1 else 0
    let I₁ : ℝ≥0∞ := if θ₁ < x then 1 else 0
    let ςE := ENNReal.ofReal ς
    let ChE := ENNReal.ofReal Ch
    let q₁ := ENNReal.ofReal (γ / Ch)
    let q₂ := ENNReal.ofReal γ
    P ^ (1 / p) ≤
      ENNReal.ofReal Csl *
        ((Mroot + ENNReal.ofReal χ * K * (ςE + (1 + ςE) * (q₁ + I₀))) * t * X ^ (1 / p)) +
      ((ENNReal.ofReal ε + ChE * I₁) * ((1 + ςE) * 1 * K * t * X ^ (1 / p)) +
        ChE * ((1 + ςE) * q₁ * K * t * X ^ (1 / p)) +
        1 * ((1 + ςE) * q₂ * K * t * X ^ (1 / p))) →
    P ≤ (ENNReal.ofReal Ctr * t) ^ p * R * X * ENNReal.ofReal (phiWeight csg θ₁ CΦ p x) := by
  refine tree_recursion_close_of_budgets (K₀ := 2) (B₀ := 3)
    hCtr hsl h8 hχ hCh hε hς hς₁ hγ hcsg hθ₁ hq hq₄ hθ₀ (one_le_two.trans hp)
    (by norm_num) (by norm_num) ?_ hΓ₀ (by linarith only [hΓ₀]) hLarge t R X P
  calc
    _ ≤ (9 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (one_div_le_one_div_of_le zero_lt_two hp)
    _ = 3 := by rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end AnomalousScaling.Weighted
