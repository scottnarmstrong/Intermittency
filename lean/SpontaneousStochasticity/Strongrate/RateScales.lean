module

public import SpontaneousStochasticity.Interfaces.Strongrate
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Triadic scales for the base and induction estimates -/

public section

namespace SpontaneousStochasticity.Strongrate

open Interfaces

/-- Select the positive exponent in sections/07-exits.tex:290 from `p.rate`. -/
theorem exists_strongrate_exponent_cond (h_rate : Bilinear.rateStmt)
    (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∃ kappa : ℝ, Common.isResolventRateExponent d cstar kappa ∧
      0 < Interfaces.Strongrate.strongRateExponent d kappa := by
  obtain ⟨kappa, hk⟩ := h_rate.2 d cstar hd hcstar
  refine ⟨kappa, hk, ?_⟩
  have hp := hk.1
  unfold Interfaces.Strongrate.strongRateExponent
  positivity

private theorem exists_strongrate_mesh {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ n : ℤ, n ≤ 0 ∧ t / 3 ≤ (3 : ℝ) ^ n ∧ (3 : ℝ) ^ n ≤ t := by
  let l := Real.logb 3 t
  let n := ⌊l⌋
  have h3 : (1 : ℝ) < 3 := by norm_num
  have hl : l ≤ 0 := by
    change Real.logb 3 t ≤ 0
    exact (Real.logb_le_iff_le_rpow h3 ht).mpr (by rwa [Real.rpow_zero])
  have hn : (n : ℝ) ≤ l := Int.floor_le _
  have hn' : l < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have he : (3 : ℝ) ^ l = t := Real.rpow_logb (by norm_num) (by norm_num) ht
  have hu : (3 : ℝ) ^ n ≤ t := by
    rw [← Real.rpow_intCast, ← he]
    exact Real.rpow_le_rpow_of_exponent_le h3.le hn
  have hd : t ≤ (3 : ℝ) ^ n * 3 := by
    rw [← he, ← Real.rpow_intCast]
    calc
      _ ≤ (3 : ℝ) ^ ((n : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le h3.le hn'.le
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  exact ⟨n, by exact_mod_cast hn.trans hl, (div_le_iff₀ (by norm_num)).2 hd, hu⟩

private theorem strongrate_mesh_inverse {d : ℕ} {n : ℤ} {t : ℝ}
    (ht : 0 < t) (hn : t / 3 ≤ (3 : ℝ) ^ n) :
    (3 : ℝ) ^ (-(d : ℤ) * n) ≤ (3 : ℝ) ^ d * (t ^ d)⁻¹ := by
  rw [neg_mul, mul_comm (d : ℤ), zpow_neg, zpow_mul, zpow_natCast]
  have hpos : 0 < (t / 3) ^ d := pow_pos (by positivity) _
  refine (inv_anti₀ hpos (pow_le_pow_left₀ (by positivity) hn d)).trans_eq ?_
  rw [div_pow, inv_div, div_eq_mul_inv]

/-- At the single-resolvent scale, both squared errors have exponent
`kappa / (d + 1)`. -/
theorem exists_strongrate_single_scale (d : ℕ) {kappa nu : ℝ}
    (hk : 0 < kappa) (hnu : 0 < nu) (hnu1 : nu ≤ 1) :
    let a := kappa / ((d : ℝ) + 1)
    ∃ n : ℤ, n ≤ 0 ∧ (3 : ℝ) ^ n ≤ nu ^ a ∧
      (3 : ℝ) ^ (-(d : ℤ) * n) * nu ^ kappa ≤ (3 : ℝ) ^ d * nu ^ a := by
  intro a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ht := Real.rpow_pos_of_pos hnu a
  obtain ⟨n, hn, hlo, hhi⟩ :=
    exists_strongrate_mesh ht (Real.rpow_le_one hnu.le hnu1 ha)
  refine ⟨n, hn, hhi, ?_⟩
  calc
    _ ≤ (3 : ℝ) ^ d * ((nu ^ a) ^ d)⁻¹ * nu ^ kappa :=
      mul_le_mul_of_nonneg_right (strongrate_mesh_inverse ht hlo) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_mul_natCast hnu.le, ← Real.rpow_neg hnu.le,
        ← Real.rpow_add hnu]
      congr 2
      have hh : a * ((d : ℝ) + 1) = kappa :=
        div_mul_cancel₀ _ (by positivity)
      linarith only [hh]

/-- At the induction scale, the oscillation and the sum of deterministic-load
errors both have exponent `kappa'`. -/
theorem exists_strongrate_induction_scale (d : ℕ) {kappa nu : ℝ}
    (hk : 0 < kappa) (hnu : 0 < nu) (hnu1 : nu ≤ 1) :
    let b := Interfaces.Strongrate.strongRateExponent d kappa
    ∃ n : ℤ, n ≤ 0 ∧ ((3 : ℝ) ^ n) ^ (1 / 2 : ℝ) ≤ nu ^ b ∧
      (3 : ℝ) ^ (-(d : ℤ) * n) * nu ^ ((2 * (d : ℝ) + 1) * b) ≤
        (3 : ℝ) ^ d * nu ^ b := by
  intro b
  have hb : 0 ≤ b := by
    dsimp [b, Interfaces.Strongrate.strongRateExponent]
    positivity
  have ht := Real.rpow_pos_of_pos hnu (2 * b)
  obtain ⟨n, hn, hlo, hhi⟩ :=
    exists_strongrate_mesh ht (Real.rpow_le_one hnu.le hnu1 (by positivity))
  refine ⟨n, hn, ?_, ?_⟩
  · refine (Real.rpow_le_rpow (by positivity) hhi (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hnu.le]
    congr 1
    ring
  · calc
      _ ≤ (3 : ℝ) ^ d * ((nu ^ (2 * b)) ^ d)⁻¹ * nu ^ ((2 * (d : ℝ) + 1) * b) :=
        mul_le_mul_of_nonneg_right (strongrate_mesh_inverse ht hlo) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_mul_natCast hnu.le, ← Real.rpow_neg hnu.le,
          ← Real.rpow_add hnu]
        congr 2
        ring

end SpontaneousStochasticity.Strongrate
