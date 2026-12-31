module

public import LagrangianIntermittency.Invariance.Parameters.Defs
import LagrangianIntermittency.Invariance.Parameters.Bounds

/-! # The arithmetic of the error terms of Proposition `p.clt`, Steps 3–5

`sections/10-clt.tex:100`: `k^{-1/15} ≤ 2γ^{1/240}`, the other powers of `k`, `3^{-(n-n₁)}` and
`γ^{1/2}|log γ|` in terms of these, and the collection of the errors of Steps 3–5 into `η₀(s)`. -/

public section

namespace LagrangianIntermittency.Invariance

/-- The error terms of Steps 3–5 in the powers `v = k^{-1/15}` of `k` and `u = γ^{1/240}` add up to
at most `η₀(s)` (`10:100`). -/
theorem llclt2_collect {Cr cex D N ρ' u v th g s sp A B C E : ℝ} (hCr : 0 ≤ Cr)
    (hcex : 0 < cex) (hD : 0 ≤ D) (hN : 0 ≤ N) (hρ' : 0 ≤ ρ') (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvu : v ≤ 2 * u) (hth : 0 ≤ th) (hg : 0 ≤ g) (hssp : s ≤ sp)
    (hC : C = 1 + 162 * Cr + 6 + 4 / cex + 6 * D + 2 * D * (3 + 4 * ρ') + 2 * N)
    (hA : A ≤ 2 * v + (2 * (v / cex) + D * (3 * v)) + th) (hB : B ≤ 162 * Cr * g)
    (hE : E ≤ v + 2 * N * th + Real.sqrt (2 * s) * D * (3 / 2 * v + ρ' * (4 * u))) :
    A + B + E ≤ C * (g + (1 + Real.sqrt sp) * u + th) := by
  have hsp : 0 ≤ Real.sqrt sp := Real.sqrt_nonneg _
  have hsq : Real.sqrt (2 * s) ≤ 2 * (1 + Real.sqrt sp) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hssp zero_le_two)).trans ?_
    rw [Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
    exact (mul_le_mul_of_nonneg_right h2 hsp).trans (by linarith)
  have h1 : v / cex ≤ 2 * u / cex := div_le_div_of_nonneg_right hvu hcex.le
  have h2 : D * (3 * v) ≤ D * (6 * u) := mul_le_mul_of_nonneg_left (by linarith) hD
  have h3 : Real.sqrt (2 * s) * D * (3 / 2 * v + ρ' * (4 * u)) ≤
      2 * (1 + Real.sqrt sp) * D * ((3 + 4 * ρ') * u) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right hsq hD) (by linarith)
      (add_nonneg (by linarith) (mul_nonneg hρ' (by linarith))) (by positivity)
  set w : ℝ := (1 + Real.sqrt sp) * u with hw
  have hw0 : 0 ≤ w := mul_nonneg (by linarith) hu
  have huw : u ≤ w := le_mul_of_one_le_left hu (by linarith)
  set c : ℝ := 6 + 4 / cex + 6 * D + 2 * D * (3 + 4 * ρ') with hc
  have hc0 : 0 ≤ c := by positivity
  have hsum : A + B + E ≤ (6 + 4 / cex + 6 * D) * u + 2 * D * (3 + 4 * ρ') * w +
      (1 + 2 * N) * th + 162 * Cr * g := by
    have e1 : 2 * (1 + Real.sqrt sp) * D * ((3 + 4 * ρ') * u) = 2 * D * (3 + 4 * ρ') * w := by
      rw [hw]; ring
    have e2 : 2 * (2 * u / cex) = 4 / cex * u := by ring
    linarith
  have h4 : (6 + 4 / cex + 6 * D) * u ≤ (6 + 4 / cex + 6 * D) * w :=
    mul_le_mul_of_nonneg_left huw (by positivity)
  have hCw : c ≤ C := by rw [hC, hc]; linarith
  have hCth : 1 + 2 * N ≤ C := by
    have h4c : (0 : ℝ) ≤ 4 / cex := by positivity
    have : 0 ≤ 2 * D * (3 + 4 * ρ') := by positivity
    rw [hC]; linarith
  have hCg : 162 * Cr ≤ C := by
    have h4c : (0 : ℝ) ≤ 4 / cex := by positivity
    have : 0 ≤ 2 * D * (3 + 4 * ρ') := by positivity
    rw [hC]; linarith
  have h5 := mul_le_mul_of_nonneg_right hCw hw0
  have h6 := mul_le_mul_of_nonneg_right hCth hth
  have h7 := mul_le_mul_of_nonneg_right hCg hg
  have e3 : c * w = (6 + 4 / cex + 6 * D) * w + 2 * D * (3 + 4 * ρ') * w := by rw [hc]; ring
  linarith

/-- The numerical bounds on `k`, `n - n₁` and `γ` used in the collection of the errors. -/
theorem llclt2_numbers {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    let v : ℝ := (ltpar_k γ : ℝ) ^ (-(1 / 15 : ℝ))
    v ≤ 2 * γ ^ (1 / 240 : ℝ) ∧ (ltpar_k γ : ℝ) ^ (-(1 / 5 : ℝ)) ≤ v ∧
      1 / Real.sqrt (ltpar_k γ) ≤ v ∧ 1 / (ltpar_k γ : ℝ) ≤ v ∧
      ((ltpar_k γ : ℝ) ^ (2 / 15 : ℝ))⁻¹ ≤ v ∧ ((3 : ℝ) ^ ltpar_dn1 γ)⁻¹ ≤ 3 * v ∧
      Real.sqrt γ * |Real.log γ| ≤ 4 * γ ^ (1 / 240 : ℝ) := by
  intro v
  have hk1 : (1 : ℝ) ≤ ltpar_k γ := by exact_mod_cast ltpar_one_le_k hγ hγ1
  have hk0 : (0 : ℝ) < ltpar_k γ := zero_lt_one.trans_le hk1
  have hle (a : ℝ) (ha : a ≤ -(1 / 15)) : (ltpar_k γ : ℝ) ^ a ≤ v :=
    Real.rpow_le_rpow_of_exponent_le hk1 ha
  refine ⟨?_, hle _ (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : γ ^ (-(1 / 16 : ℝ)) / 2 ≤ ltpar_k γ := ltpar_half_le_k hγ hγ1
    refine (Real.rpow_le_rpow_of_nonpos (div_pos (Real.rpow_pos_of_pos hγ _) two_pos) h1
      (by norm_num)).trans ?_
    rw [Real.div_rpow (Real.rpow_nonneg hγ.le _) zero_le_two, ← Real.rpow_mul hγ.le,
      show -(1 / 16 : ℝ) * -(1 / 15) = 1 / 240 by norm_num, Real.rpow_neg zero_le_two,
      div_inv_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hγ.le _)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 15 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  · rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hk0.le]
    exact hle _ (by norm_num)
  · rw [one_div, ← Real.rpow_neg_one]
    exact hle _ (by norm_num)
  · rw [← Real.rpow_neg hk0.le]
    exact hle _ (by norm_num)
  · have h1 : Real.logb 3 (ltpar_k γ) / 15 < ltpar_dn1 γ + 1 := Nat.lt_floor_add_one _
    have h2 : (3 : ℝ) ^ (Real.logb 3 (ltpar_k γ) * (1 / 15)) ≤ 3 ^ ((ltpar_dn1 γ : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk0,
      Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast] at h2
    have h3 : (0 : ℝ) < 3 ^ ltpar_dn1 γ := by positivity
    have h4 : 0 < (ltpar_k γ : ℝ) ^ (1 / 15 : ℝ) := Real.rpow_pos_of_pos hk0 _
    rw [show v = ((ltpar_k γ : ℝ) ^ (1 / 15 : ℝ))⁻¹ from Real.rpow_neg hk0.le _, ← div_eq_mul_inv,
      le_div_iff₀ h4, inv_mul_le_iff₀ h3]
    exact h2
  · have h1 := (Real.abs_log_mul_self_rpow_lt γ (1 / 4) hγ hγ1 (by norm_num)).le
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ.le _),
      show (1 : ℝ) / (1 / 4) = 4 by norm_num] at h1
    have h2 : γ ^ (1 / 4 : ℝ) ≤ γ ^ (1 / 240 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num)
    have e : Real.sqrt γ = γ ^ (1 / 4 : ℝ) * γ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hγ, Real.sqrt_eq_rpow]; norm_num
    rw [e]
    calc γ ^ (1 / 4 : ℝ) * γ ^ (1 / 4 : ℝ) * |Real.log γ|
        = (|Real.log γ| * γ ^ (1 / 4 : ℝ)) * γ ^ (1 / 4 : ℝ) := by ring
      _ ≤ 4 * γ ^ (1 / 240 : ℝ) := mul_le_mul h1 h2 (Real.rpow_nonneg hγ.le _) (by norm_num)

end LagrangianIntermittency.Invariance
