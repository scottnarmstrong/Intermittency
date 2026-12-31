module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Squaring the centered response estimate

This is the numerical step in `sections/10-bounded.tex:51–59`. For small matched error the centered
response is bounded, so the shell-band mean enters as an additive deterministic term.
-/

public section

namespace QuenchedIntermittency

/-- For small matched error, retain the actual shift cost through squaring. -/
theorem band_response_sq_cases_with_mean {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {J E M₀ γ r p δ : ℝ}, 0 ≤ J → 0 ≤ E → 0 ≤ M₀ → 0 < γ → γ ≤ 1 →
        0 ≤ r → 1 ≤ p → D * M₀ * Real.sqrt γ ≤ 1 →
        let B := D * M₀ * Real.sqrt γ
        let P := D * (1 + E + B) ^ 2 * (E + B)
        let M := 1 + M₀
        0 ≤ δ → δ ≤ D * M * (r + 1) * Real.sqrt γ * p →
        Real.sqrt J ≤ 2 * (P + δ * (1 + P)) →
        J ≤ C * (if E ≤ 1 then E ^ 2 + (B + δ) ^ 2
          else M ^ 2 * (r + 1) ^ 2 * p ^ 2 * E ^ 6) := by
  let L := 100 * D ^ 2
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hL : 1 ≤ L := by
    dsimp only [L]
    nlinarith only [hD, sq_nonneg (D - 1)]
  refine ⟨2 * L ^ 2, by nlinarith only [hL, sq_nonneg (L - 1)], ?_⟩
  intro J E M₀ γ r p δ hJ hE hM₀ hγ hγ₁ hr hp hB₁ B P M hδ hcap hresponse
  have hM : 1 ≤ M := by dsimp only [M]; linarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hγsqrt₁ := (Real.sqrt_le_sqrt hγ₁).trans_eq Real.sqrt_one
  by_cases h : E ≤ 1
  · rw [ite_eq_left h]
    have hPlin : P ≤ 9 * D * (E + B) := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + E + B)
        (show 1 + E + B ≤ 3 by linarith only [h, hB₁]) 2
      dsimp only [P]
      simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num, mul_comm D (9 : ℝ), mul_assoc] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hD₀) (add_nonneg hE hB)
    have hEB : E + B ≤ 2 := by linarith only [h, hB₁]
    have hPB : P ≤ 18 * D :=
      hPlin.trans (by nlinarith only [mul_le_mul_of_nonneg_left hEB hD₀])
    have hlin : Real.sqrt J ≤ L * (E + (B + δ)) := by
      refine hresponse.trans ?_
      have hδP := mul_le_mul_of_nonneg_left (add_le_add_left hPB 1) hδ
      have hEL : 18 * D ≤ L := by dsimp only [L]; nlinarith only [hD, sq_nonneg (D - 1)]
      have hδL : 2 * (1 + 18 * D) ≤ L := by
        dsimp only [L]
        nlinarith only [hD, sq_nonneg (D - 1)]
      nlinarith only [hPlin, hδP, mul_le_mul_of_nonneg_right hEL (add_nonneg hE hB),
        mul_le_mul_of_nonneg_right hδL hδ]
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlin 2
    rw [Real.sq_sqrt hJ, mul_pow] at hs
    have hsq : (E + (B + δ)) ^ 2 ≤ 2 * (E ^ 2 + (B + δ) ^ 2) := by
      nlinarith only [sq_nonneg (E - (B + δ))]
    exact hs.trans ((mul_le_mul_of_nonneg_left hsq (sq_nonneg L)).trans_eq (by ring))
  · rw [ite_eq_right h]
    have hE₁ : 1 ≤ E := le_of_lt (lt_of_not_ge h)
    have hPbig : P ≤ 18 * D * E ^ 3 := by
      have h₁ : 1 + E + B ≤ 3 * E := by linarith only [hE₁, hB₁]
      have h₂ : E + B ≤ 2 * E := by linarith only [hE₁, hB₁]
      calc
        P ≤ D * (3 * E) ^ 2 * (2 * E) := by dsimp only [P]; gcongr
        _ = _ := by ring
    let v := M * (r + 1) * p
    have hv : 1 ≤ v := by
      dsimp only [v]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM (by linarith only [hr])) hp
    have hE₃ : 1 ≤ E ^ 3 := one_le_pow₀ hE₁
    have hPv : P ≤ 18 * D * (v * E ^ 3) := by
      refine hPbig.trans ?_
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hE 3) hv) (by positivity)
    have hδv : D * M * (r + 1) * Real.sqrt γ * p ≤ D * v := by
      dsimp only [v]
      calc
        _ = (D * M * (r + 1) * p) * Real.sqrt γ := by ring
        _ ≤ _ := by
          have hbase : 0 ≤ D * M * (r + 1) * p := by positivity
          simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hγsqrt₁ hbase
    have hroot : Real.sqrt J ≤ L * (v * E ^ 3) := by
      refine hresponse.trans ?_
      have hP' : 1 + P ≤ (1 + 18 * D) * E ^ 3 := by nlinarith only [hPbig, hE₃]
      have hprod := mul_le_mul (hcap.trans hδv) hP' (by linarith only [hP]) (by positivity)
      have hLL : 2 * (18 * D + D * (1 + 18 * D)) ≤ L := by
        dsimp only [L]
        nlinarith only [hD, sq_nonneg (D - 1)]
      nlinarith only [hPv, hprod, mul_le_mul_of_nonneg_right hLL
        (mul_nonneg (zero_le_one.trans hv) (pow_nonneg hE 3))]
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rw [Real.sq_sqrt hJ] at hs
    refine hs.trans ?_
    dsimp only [v]
    have hpow : (L * (M * (r + 1) * p * E ^ 3)) ^ 2 =
        L ^ 2 * (M ^ 2 * (r + 1) ^ 2 * p ^ 2 * E ^ 6) := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg L]) (by positivity)

/-- A common quadratic bound for the small matched error and a sixth-power
bound for the rare large matched error. -/
theorem band_response_sq_cases {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {J E M₀ γ r p : ℝ}, 0 ≤ J → 0 ≤ E → 0 ≤ M₀ → 0 < γ → γ ≤ 1 →
        0 ≤ r → 1 ≤ p → D * M₀ * Real.sqrt γ ≤ 1 →
        let B := D * M₀ * Real.sqrt γ
        let P := D * (1 + E + B) ^ 2 * (E + B)
        let M := 1 + M₀
        Real.sqrt J ≤ 2 * (P + D * M * (r + 1) * Real.sqrt γ * p * (1 + P)) →
        J ≤ C * (if E ≤ 1 then E ^ 2 + M ^ 2 * (r + 1) ^ 2 * γ * p ^ 2
          else M ^ 2 * (r + 1) ^ 2 * p ^ 2 * E ^ 6) := by
  obtain ⟨C, hC, hcases⟩ := band_response_sq_cases_with_mean hD
  have hfactor : 1 ≤ (2 * D) ^ 2 := by nlinarith only [hD, sq_nonneg (D - 1)]
  refine ⟨C * (2 * D) ^ 2, one_le_mul_of_one_le_of_one_le hC hfactor, ?_⟩
  intro J E M₀ γ r p hJ hE hM₀ hγ hγ₁ hr hp hB₁ B P M hresponse
  let v := M * (r + 1) * p
  have hv : M₀ ≤ v := by
    have hm : M₀ ≤ M := by dsimp only [M]; linarith
    have hm₀ : 0 ≤ M := hM₀.trans hm
    exact hm.trans ((le_mul_of_one_le_right hm₀ (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) hp))
  let δ := D * M * (r + 1) * Real.sqrt γ * p
  have hδ : 0 ≤ δ := by dsimp only [δ, M]; positivity
  have hcase := hcases hJ hE hM₀ hγ hγ₁ hr hp hB₁ hδ le_rfl hresponse
  rw [mul_assoc]
  refine hcase.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC))
  by_cases h : E ≤ 1
  · rw [ite_eq_left h, ite_eq_left h]
    have hBδ : B + δ ≤ (2 * D) * (v * Real.sqrt γ) := by
      have hh := mul_le_mul_of_nonneg_right hv (mul_nonneg (zero_le_one.trans hD)
        (Real.sqrt_nonneg γ))
      dsimp only [B, δ, v] at *
      nlinarith only [hh]
    have hsq := pow_le_pow_left₀ (show 0 ≤ B + δ by dsimp only [B]; positivity) hBδ 2
    simp only [v, mul_pow, Real.sq_sqrt hγ.le] at hsq
    calc
      _ ≤ (2 * D) ^ 2 * E ^ 2 + ((2 * D) ^ 2 * (M ^ 2 * (r + 1) ^ 2 * γ * p ^ 2)) := by
        apply add_le_add (le_mul_of_one_le_left (sq_nonneg _) hfactor)
        exact hsq.trans_eq (by ring)
      _ = _ := by ring
  · rw [ite_eq_right h, ite_eq_right h]
    exact le_mul_of_one_le_left (by positivity) hfactor

end QuenchedIntermittency
