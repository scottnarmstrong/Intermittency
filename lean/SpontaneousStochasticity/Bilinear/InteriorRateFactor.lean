module

public import SpontaneousStochasticity.Bilinear.SensitivityDecay
import SpontaneousStochasticity.Bilinear.RegionalPowers
import SpontaneousStochasticity.ABKHomogenization.Homogenization

/-! # The uniform scale factor in the interior contribution -/

public section

namespace SpontaneousStochasticity.Bilinear

open ABKHomogenization Homogenization Interfaces MeasureTheory Pairing Set
open scoped ENNReal

/-- Absorb the bounded effective diffusivity into a constant at fixed
outer scale, leaving the interior viscosity gain of sections/06-rate.tex:396.
The hypothesis supplies `e.rate.iterate`. -/
theorem bilinear_interior_rate_factor_cond (h_iterate : Iterate.rateIterateStmt)
    (d : ℕ) (cstar Creg : ℝ) (hcs : 0 < cstar) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ κ₁ gamma0 : ℝ, 0 < κ₁ ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ gamma0 → ∀ M : ℕ,
        ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (ν : Ioi (0 : ℝ)), (ν : ℝ) ≤ 1 →
            let n := (M : ℤ) - ⌊(κ₁ / 4) * Real.logb 3 (ν : ℝ)⁻¹⌋
            let s := (effectiveDiffusivity P hP n ν : ℝ)
            ENNReal.ofReal (((3 : ℝ) ^ n)⁻¹ ^ 2) *
                (ENNReal.ofReal s * localPairingFourthMoment hP Creg n ν) ≤
              ENNReal.ofReal (C * (ν : ℝ) ^ (κ₁ / 2)) := by
  intro hreg
  obtain ⟨κ₁, CI, gI, hκ₁, hκ₁lt, hCI, hgI, hgIcap, hI⟩ :=
    bilinear_diffusivity_pairing_decay_cond h_iterate d cstar hcs hd Creg hreg
  obtain ⟨gD, hgD, _, hD⟩ := effectiveDiffusivity_scaling_and_size d cstar hcs
  refine ⟨κ₁, min gI gD, hκ₁, lt_min hgI hgD, (min_le_left _ _).trans hgIcap, ?_⟩
  intro γ hγ hsmall M
  let L := 2 * Real.sqrt (1 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (M : ℝ)))
  let A := CI * (Real.sqrt γ)⁻¹ * L ^ (1 - κ₁)
  let B := ((3 : ℝ) ^ (-(M : ℤ))) ^ 2
  have hL : 0 < L := by dsimp only [L]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro P hP ν hν₁ n s
  have hn := (bilinear_cellScale_bounds hκ₁ ν.property hν₁ (M : ℤ)).1
  have hn' : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn
  let U := (ν : ℝ) ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (n : ℝ))
  have hU : 0 < U := by dsimp only [U]; have := ν.property; positivity
  have hpow := Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ)) (by norm_num)
    (mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2 * γ by positivity))
  have hνsq : (ν : ℝ) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ν.property.le hν₁ 2
  have hs : s ≤ L := calc
    _ ≤ 2 * Real.sqrt U :=
      (div_le_iff₀ (Real.sqrt_pos.2 hU)).mp
        (hD γ hγ (hsmall.trans (min_le_right _ _)) P hP n ν).2.1.2
    _ ≤ L := by
      dsimp only [U, L]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add hνsq
        (mul_le_mul_of_nonneg_left hpow (by positivity)))) (by norm_num)
  have hspos : 0 < s := (effectiveDiffusivity P hP n ν).property
  have hsκ := Real.rpow_le_rpow hspos.le hs (sub_nonneg.mpr hκ₁lt.le)
  have hd := hI γ hγ (hsmall.trans (min_le_left _ _)) P hP n ν
  let a := (3 : ℝ) ^ n
  have ha : 0 < a := zpow_pos (by norm_num) _
  refine (mul_le_mul_right hd (ENNReal.ofReal (a⁻¹ ^ 2))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hscale : a⁻¹ ^ 2 * (ν : ℝ) ^ κ₁ ≤ B * (ν : ℝ) ^ (κ₁ / 2) := by
    simpa only [a, B, zpow_neg] using bilinear_interior_power_le hκ₁ ν.property hν₁ (M : ℤ)
  calc
    _ = (CI * (Real.sqrt γ)⁻¹ * s ^ (1 - κ₁)) * (a⁻¹ ^ 2 * (ν : ℝ) ^ κ₁) := by ring
    _ ≤ A * (B * (ν : ℝ) ^ (κ₁ / 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsκ (by positivity))
        hscale (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ν.property.le _)) hA.le
    _ = _ := by ring

end SpontaneousStochasticity.Bilinear
