module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import LagrangianIntermittency.Cubes.Oscillation.Height

/-! # The parameters of §12: the consequences `e.mp.consequences`

`sections/09-path.tex:42-45`: for `γ ≤ γ_R`, `ϱ_{n+2} ≤ R` and `2 ≤ p ≤ p♯`, `γ p² h ≤ c♯² ≤ ¼`, `p √γ ≤ 1`,
`C_row B_R(H)/h ≤ H/2`, `H ≤ γ(m − n − 2) log 3`, and the elementary bounds on `A_d`. -/

public section

open AnomalousScaling IntermittentField

namespace LagrangianIntermittency.PathMoments

/-- `γ p² h ≤ c♯² ≤ ¼` and `p √γ ≤ 1` for `p ≤ c♯ (γh)^{−1/2}`. -/
theorem ljmpar_order_consequences {csharp γ h p : ℝ} (hc0 : 0 ≤ csharp) (hc : csharp ≤ 1 / 2)
    (hγ : 0 < γ) (hh : 1 ≤ h) (hp0 : 0 ≤ p) (hp : p ≤ csharp * (γ * h) ^ (-(1 / 2 : ℝ))) :
    γ * p ^ 2 * h ≤ csharp ^ 2 ∧ csharp ^ 2 ≤ 1 / 4 ∧ p * Real.sqrt γ ≤ 1 := by
  have hx : 0 < γ * h := mul_pos hγ (by linarith)
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.2 hx)] at hp
  have h1 : γ * p ^ 2 * h ≤ csharp ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg hp0 (Real.sqrt_nonneg _)) hp 2
    rw [mul_pow, Real.sq_sqrt hx.le] at this
    linarith
  have h2 : csharp ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hc0 hc 2).trans (by norm_num)
  refine ⟨h1, h2, ?_⟩
  have h3 : (p * Real.sqrt γ) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hγ.le]
    have : p ^ 2 * γ ≤ γ * p ^ 2 * h := by
      rw [mul_comm]
      exact le_mul_of_one_le_right (by positivity) hh
    linarith
  exact (sq_le_sq₀ (by positivity) zero_le_one).1 h3

/-- The bounds on the height `H = H_m(n)` under the ceiling `ϱ_{n+2} ≤ R` (`e.height.id`): `R ≥ 0`,
`γ(m − n − 2) log 3 / (1 + R) ≤ H ≤ γ(m − n − 2) log 3` (in particular `H ≥ 0`), `H ≤ B_R(H)`, and
`C_row B_R(H)/h ≤ H/2` when `h ≥ 2 C_row (1 + R)`. -/
theorem ljmpar_height_consequences {cstar γ ν h Crow R : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hν : 0 ≤ ν) {n m : ℤ} (hnm : n + 2 ≤ m)
    (hR : molecularRatio ν γ cstar (n + 2) ≤ R) (hh : 0 < h) (hCrow : 0 ≤ Crow)
    (hrow : 2 * Crow * (1 + R) ≤ h) :
    let H := height ν γ cstar m n
    0 ≤ R ∧ 0 ≤ H ∧ γ * ((m : ℝ) - n - 2) * Real.log 3 / (1 + R) ≤ H ∧
      H ≤ γ * ((m : ℝ) - n - 2) * Real.log 3 ∧ H ≤ heightError R H ∧
      Crow / h * heightError R H ≤ H / 2 := by
  intro H
  obtain ⟨-, hlow, hup⟩ :=
    exp_two_mul_height_and_bounds cstar hcstar γ hγ ν hν n m (by omega)
  have hρ : 0 ≤ molecularRatio ν γ cstar (n + 2) := by
    have := hcstar.1
    have := hγ.1
    unfold molecularRatio
    positivity
  have hR0 : 0 ≤ R := hρ.trans hR
  have ht : 0 ≤ γ * ((m : ℝ) - n - 2) * Real.log 3 := by
    have : (n : ℝ) + 2 ≤ m := by exact_mod_cast hnm
    exact mul_nonneg (mul_nonneg hγ.1.le (by linarith)) (Real.log_nonneg (by norm_num))
  have hlo : γ * ((m : ℝ) - n - 2) * Real.log 3 / (1 + R) ≤ H :=
    (div_le_div_of_nonneg_left ht (by linarith) (by linarith)).trans ((le_max_left _ _).trans hlow)
  have hH : 0 ≤ H := (div_nonneg ht (by linarith)).trans hlo
  refine ⟨hR0, hH, hlo, hup, liosc_le_heightError hR0 hH, ?_⟩
  have h1 : heightError R H ≤ (1 + R) * H := min_le_left _ _
  have h2 : Crow / h * (1 + R) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]
    linarith
  calc Crow / h * heightError R H ≤ Crow / h * ((1 + R) * H) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hCrow hh.le)
    _ = Crow / h * (1 + R) * H := by ring
    _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right h2 hH
    _ = H / 2 := by ring

/-- `A_d(p) ≤ p²/4` for `p ≥ 2`. -/
theorem ljmpar_growthExponent_le (d : ℕ) {p : ℝ} (hp : 2 ≤ p) : growthExponent d p ≤ p ^ 2 / 4 := by
  unfold growthExponent
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (by linarith : (0 : ℝ) ≤ p))
    (by linarith : (0 : ℝ) ≤ p - 2)]


end LagrangianIntermittency.PathMoments
