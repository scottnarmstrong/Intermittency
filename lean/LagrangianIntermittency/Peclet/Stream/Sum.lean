module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The sum over the scales `k` of `3^{-(γ/2)|k-l|}(√q + √(1+|k-l|))` (`05:36-37`)

The scalar series behind Lemma 5.2: `∑_k ρ^{|k-l|} (√q + κ √(1+|k-l|)) ≤ 2(4√q/γ + 11 κ γ^{-3/2})`
for `ρ = 3^{-γ/2}`, `0 < γ ≤ 1/4`.
-/

public section

open scoped ENNReal

namespace LagrangianIntermittency

/-- Each value `j` is attained by at most two `r : ℕ` in `r ↦ |u - r|`. -/
theorem listream_tsum_natAbs_le (u : ℤ) (g : ℕ → ℝ≥0∞) :
    ∑' r : ℕ, g (u - r).natAbs ≤ 2 * ∑' j : ℕ, g j := by
  have hinj : Function.Injective fun r : ℕ ↦ u - (r : ℤ) := fun a b h ↦ by simpa using h
  set G : ℤ → ℝ≥0∞ := fun z ↦ g z.natAbs with hG
  have h1 : ∑' r : ℕ, g (u - r).natAbs ≤ ∑' z : ℤ, G z :=
    ENNReal.tsum_comp_le_tsum_of_injective hinj G
  have h2 : ∑' z : ℤ, G z = ∑' j : ℕ, G j + ∑' j : ℕ, G (-((j : ℤ) + 1)) :=
    tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable
  have h3 : ∑' j : ℕ, G (-((j : ℤ) + 1)) ≤ ∑' j : ℕ, g j := by
    have e : ∀ j : ℕ, G (-((j : ℤ) + 1)) = g (j + 1) := fun j ↦ by
      simp only [hG]; congr 1
    simp_rw [e]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun j : ℕ ↦ j + 1) Nat.succ_injective g
  have h4 : ∑' j : ℕ, G j = ∑' j : ℕ, g j := by simp [hG]
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ ∑' j : ℕ, g j + ∑' j : ℕ, g j := by rw [h4]; exact add_le_add le_rfl h3
    _ = 2 * ∑' j : ℕ, g j := by ring

private theorem listream_rho {γ : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) :
    0 < (3 : ℝ) ^ (-(γ / 2)) ∧ (3 : ℝ) ^ (-(γ / 2)) ≤ 1 - γ / 4 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  have hl : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le
  set x := Real.log 3 * (γ / 2) with hx
  have hx0 : γ / 2 ≤ x := by nlinarith
  have hx1 : x ≤ 1 := by
    have : Real.log 3 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.add_one_le_exp 2
      linarith
    nlinarith
  rw [show (3 : ℝ) ^ (-(γ / 2)) = Real.exp (-x) by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring]
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp (-x) * (1 + x) ≤ 1 := by
    rw [Real.exp_neg]
    calc (Real.exp x)⁻¹ * (1 + x) ≤ (Real.exp x)⁻¹ * Real.exp x :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
  have h3 : 0 < Real.exp (-x) := Real.exp_pos _
  nlinarith

/-- The scalar series: `∑_j A ρ^j B (√q + κ √(1+j)) ≤ A B (4√q/γ + 11 κ/(γ√γ))`, `ρ = 3^{-γ/2}`. -/
theorem listream_series_le {γ q A B κ : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 ≤ κ) :
    ∑' j : ℕ, ENNReal.ofReal (A * (3 : ℝ) ^ (-(γ / 2) * (j : ℝ))) *
        ENNReal.ofReal (B * (Real.sqrt q + κ * Real.sqrt (1 + j))) ≤
      ENNReal.ofReal (A * B * (4 * Real.sqrt q / γ + 11 * κ / (γ * Real.sqrt γ))) := by
  obtain ⟨hρ0, hρ1⟩ := listream_rho hγ hγ4
  set ρ := (3 : ℝ) ^ (-(γ / 2)) with hρ
  have hρlt : ρ < 1 := by linarith
  have hpow : ∀ j : ℕ, (3 : ℝ) ^ (-(γ / 2) * (j : ℝ)) = ρ ^ j := fun j ↦ by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  simp_rw [hpow, ← ENNReal.ofReal_mul (show 0 ≤ A * ρ ^ _ by positivity)]
  have hg : 0 < 1 - ρ := by linarith
  have hs0 : Summable fun j : ℕ ↦ ρ ^ j := summable_geometric_of_lt_one hρ0.le hρlt
  have hs1 : Summable fun j : ℕ ↦ (j : ℝ) * ρ ^ j := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ)
      (by rw [Real.norm_eq_abs, abs_of_pos hρ0]; exact hρlt)
  have hS0 : ∑' j : ℕ, ρ ^ j = (1 - ρ)⁻¹ := tsum_geometric_of_lt_one hρ0.le hρlt
  have hS1 : ∑' j : ℕ, (j : ℝ) * ρ ^ j = ρ / (1 - ρ) ^ 2 := by
    simpa using tsum_coe_mul_geometric_of_norm_lt_one
      (r := ρ) (by rw [Real.norm_eq_abs, abs_of_pos hρ0]; exact hρlt)
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hsqγ : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
  have hterm : ∀ j : ℕ, A * ρ ^ j * (B * (Real.sqrt q + κ * Real.sqrt (1 + j))) ≤
      A * B * (Real.sqrt q * ρ ^ j + κ / (2 * Real.sqrt γ) * ((1 + γ) * ρ ^ j + γ * ((j : ℝ) * ρ ^ j))) :=
    fun j ↦ by
      have h1 : Real.sqrt (1 + j) ≤ (1 + γ * (1 + j)) / (2 * Real.sqrt γ) := by
        rw [le_div_iff₀ (by positivity)]
        have hj : 0 ≤ (1 : ℝ) + j := by positivity
        have e : Real.sqrt γ * Real.sqrt (1 + j) = Real.sqrt (γ * (1 + j)) :=
          (Real.sqrt_mul hγ.le _).symm
        have := Real.sq_sqrt (mul_nonneg hγ.le hj)
        nlinarith [sq_nonneg (1 - Real.sqrt (γ * (1 + j))), Real.sqrt_nonneg (γ * (1 + j))]
      have h2 : κ * Real.sqrt (1 + j) ≤ κ / (2 * Real.sqrt γ) * (1 + γ * (1 + j)) := by
        calc κ * Real.sqrt (1 + j) ≤ κ * ((1 + γ * (1 + j)) / (2 * Real.sqrt γ)) :=
              mul_le_mul_of_nonneg_left h1 hκ
          _ = _ := by ring
      have h3 : A * ρ ^ j * (B * (Real.sqrt q + κ * Real.sqrt (1 + j))) ≤
          A * ρ ^ j * (B * (Real.sqrt q + κ / (2 * Real.sqrt γ) * (1 + γ * (1 + j)))) := by
        gcongr
      refine h3.trans (le_of_eq ?_)
      ring
  have hsum : Summable fun j : ℕ ↦ A * B * (Real.sqrt q * ρ ^ j + κ / (2 * Real.sqrt γ) *
      ((1 + γ) * ρ ^ j + γ * ((j : ℝ) * ρ ^ j))) :=
    (((hs0.mul_left _).add (((hs0.mul_left _).add ((hs1.mul_left _))).mul_left _))).mul_left _
  have hnn : ∀ j : ℕ, 0 ≤ A * ρ ^ j * (B * (Real.sqrt q + κ * Real.sqrt (1 + j))) :=
    fun j ↦ by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn ((hsum.of_nonneg_of_le hnn hterm))]
  refine ENNReal.ofReal_le_ofReal ?_
  refine ((hsum.of_nonneg_of_le hnn hterm).tsum_le_tsum hterm hsum).trans ?_
  have hc : 0 ≤ κ / (2 * Real.sqrt γ) := by positivity
  have hT0 : (1 - ρ)⁻¹ ≤ 4 / γ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hg hγ]; linarith
  have hT1 : ρ / (1 - ρ) ^ 2 ≤ 16 / γ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : γ / 4 ≤ 1 - ρ := by linarith
    have h2 : (γ / 4) ^ 2 ≤ (1 - ρ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg γ]
  have e : ∑' i : ℕ, A * B * (Real.sqrt q * ρ ^ i + κ / (2 * Real.sqrt γ) *
      ((1 + γ) * ρ ^ i + γ * ((i : ℝ) * ρ ^ i))) =
      A * B * (Real.sqrt q * (1 - ρ)⁻¹ + κ / (2 * Real.sqrt γ) *
        ((1 + γ) * (1 - ρ)⁻¹ + γ * (ρ / (1 - ρ) ^ 2))) := by
    rw [tsum_mul_left, (hs0.mul_left _).tsum_add (((hs0.mul_left _).add (hs1.mul_left _)).mul_left _),
      tsum_mul_left, tsum_mul_left, ((hs0.mul_left _).tsum_add (hs1.mul_left _)), tsum_mul_left,
      tsum_mul_left, hS0, hS1]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA hB)
  have hq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have h4 : Real.sqrt q * (1 - ρ)⁻¹ ≤ Real.sqrt q * (4 / γ) := mul_le_mul_of_nonneg_left hT0 hq0
  have h5 : (1 + γ) * (1 - ρ)⁻¹ + γ * (ρ / (1 - ρ) ^ 2) ≤ 21 / γ := by
    have a1 : (1 + γ) * (1 - ρ)⁻¹ ≤ (5 / 4) * (4 / γ) :=
      mul_le_mul (by linarith) hT0 (by positivity) (by norm_num)
    have a2 : γ * (ρ / (1 - ρ) ^ 2) ≤ γ * (16 / γ ^ 2) := mul_le_mul_of_nonneg_left hT1 hγ.le
    have a3 : γ * (16 / γ ^ 2) = 16 / γ := by field_simp
    have a4 : (5 / 4 : ℝ) * (4 / γ) = 5 / γ := by field_simp
    rw [a3] at a2; rw [a4] at a1
    have : 5 / γ + 16 / γ = 21 / γ := by ring
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hc
  have h7 : κ / (2 * Real.sqrt γ) * (21 / γ) ≤ 11 * κ / (γ * Real.sqrt γ) := by
    have : κ / (2 * Real.sqrt γ) * (21 / γ) = (21 / 2) * κ / (γ * Real.sqrt γ) := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  calc _ ≤ Real.sqrt q * (4 / γ) + 11 * κ / (γ * Real.sqrt γ) := by linarith
    _ = _ := by ring

end LagrangianIntermittency
