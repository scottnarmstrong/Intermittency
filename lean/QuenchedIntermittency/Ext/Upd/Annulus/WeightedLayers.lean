module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Exports.ABKInputsP3
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Weighted descendant layers

The square of the response bound has a factor `(j + 1)^2 * 3^(2 γ j)`.
The subdivision weights absorb its growth uniformly at small intensity.
-/

public section

open Homogenization
open scoped ENNReal

namespace QuenchedIntermittency

/-- The expected size of the weighted geometric factor grows at most
quadratically with the subdivision depth. The bound includes the first
unweighted layer. -/
theorem weighted_layer_growth :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 / 128 → ∀ L : ℕ, γ * L ≤ 1 →
      let f (j : ℕ) := ((j : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (γ * (j : ℝ))) ^ 2
      ENNReal.ofReal (f L) +
        ∑' i : ℕ, ENNReal.ofReal (geometricWeight (1 / 32) 2 (i + L) * f (i + L)) ≤
          ENNReal.ofReal (H * ((L : ℝ) + 1) ^ 2) := by
  let q := (3 : ℝ) ^ (-(1 / 32 : ℝ))
  have hq₀ : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let u (i : ℕ) := ((i : ℝ) + 1) ^ 2 * q ^ i
  have hu₀ (i : ℕ) : 0 ≤ u i := mul_nonneg (sq_nonneg _) (pow_nonneg hq₀.le _)
  have hu : Summable u := by
    have hqn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hq₀] using hq
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hqn
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hqn
    have h₀ := summable_geometric_of_lt_one hq₀.le hq
    refine ((h₂.add (h₁.const_smul (2 : ℝ))).add h₀).congr ?_
    intro i
    dsimp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_one]
    ring
  let H := 9 + ∑' i, u i
  have hH : 1 ≤ H := by
    dsimp only [H]
    have hn : 0 ≤ ∑' i, u i := tsum_nonneg hu₀
    linarith only [hn]
  refine ⟨H, hH, ?_⟩
  intro γ hγ hγ₁ L hL f
  have htop : f L ≤ 9 * ((L : ℝ) + 1) ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hL
    rw [Real.rpow_one] at h
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _) h 2
    norm_num at hh
    simpa only [f, mul_comm] using mul_le_mul_of_nonneg_right hh (sq_nonneg ((L : ℝ) + 1))
  have hterm (i : ℕ) : geometricWeight (1 / 32) 2 (i + L) * f (i + L) ≤
      ((L : ℝ) + 1) ^ 2 * u i := by
    let j := i + L
    have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hdiscount : geometricDiscount (1 / 32) 2 ≤ 1 :=
      sub_le_self _ (Real.rpow_nonneg (by norm_num) _)
    have hdecay : (3 : ℝ) ^ (-(1 / 32 : ℝ) * 2 * (j : ℝ)) *
        ((3 : ℝ) ^ (γ * (j : ℝ))) ^ 2 ≤ q ^ i := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hγ' : -(1 / 32 : ℝ) * 2 + γ * 2 ≤ -(1 / 32 : ℝ) := by linarith only [hγ₁]
      have hmul := mul_le_mul_of_nonneg_right hγ' hj₀
      dsimp only [q, j] at *
      push_cast at hmul ⊢
      linarith only [hmul, Nat.cast_nonneg (α := ℝ) L]
    have hpol : ((j : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 * ((i : ℝ) + 1) ^ 2 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      dsimp only [j]
      push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) i)]
    change geometricWeight (1 / 32) 2 j * f j ≤ _
    unfold geometricWeight
    calc
      _ ≤ (3 : ℝ) ^ (-(1 / 32 : ℝ) * 2 * (j : ℝ)) * f j :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.rpow_nonneg (by norm_num) _) hdiscount)
          (by dsimp only [f]; positivity)
      _ = ((j : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (-(1 / 32 : ℝ) * 2 * (j : ℝ)) *
          ((3 : ℝ) ^ (γ * (j : ℝ))) ^ 2) := by dsimp only [f]; ring
      _ ≤ (((L : ℝ) + 1) ^ 2 * ((i : ℝ) + 1) ^ 2) * q ^ i :=
        mul_le_mul hpol hdecay (by positivity) (by positivity)
      _ = _ := by dsimp only [u]; ring
  refine (add_le_add (ENNReal.ofReal_le_ofReal htop)
    (ENNReal.tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal (hterm i))).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (sq_nonneg _) (hu₀ i)) (hu.mul_left _),
    tsum_mul_left, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [H]
  ring

end QuenchedIntermittency
