module

public import SpontaneousStochasticity.Smoothrate.Mesh
public import SpontaneousStochasticity.Smoothrate.Cells
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The rates of the fractional mesh error and the compressed matrix -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Set

private theorem exists_smoothrate_absorb_polynomial {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, (1 + (i : ℝ)) ^ 2 * (2 : ℝ) ^ (-b * (i : ℝ)) ≤ B := by
  let q := (2 : ℝ) ^ (-b)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hb)
  let f (n : ℕ) := (n : ℝ) ^ 2 * q ^ n
  have hf : Summable f := summable_pow_mul_geometric_of_norm_lt_one 2 hq₁
  have hfn (n) : 0 ≤ f n := mul_nonneg (sq_nonneg _) (pow_nonneg hq.le _)
  let S := ∑' i, f i
  refine ⟨S / q, div_nonneg (tsum_nonneg hfn) hq.le, fun i => ?_⟩
  apply (le_div_iff₀ hq).2
  have he : (2 : ℝ) ^ (-b * (i : ℝ)) = q ^ i :=
    Real.rpow_mul_natCast (by norm_num) _ _
  rw [he, mul_assoc, ← pow_succ]
  simpa only [f, Nat.cast_add, Nat.cast_one, add_comm] using hf.le_tsum (i + 1) (fun j _ => hfn j)

private theorem operatorCellSide_le_of_mesh (d : ℕ) (M : ℕ+) (k : ℝ) (hk : 0 ≤ k) (i : ℕ) :
    operatorCellSide M (smoothrateMesh d k hk i) ≤
      (3 : ℝ) ^ ((M : ℕ) + 1) * (2 : ℝ) ^ (-k * (i : ℝ) / (6 * (d : ℝ))) := by
  let ell := smoothrateMesh d k hk i
  have hpos : 0 < (3 : ℝ) ^ ell := pow_pos zero_lt_three _
  have he : operatorCellSide M ell = (3 : ℝ) ^ (M : ℕ) * ((3 : ℝ) ^ ell)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hpos.ne', mul_comm, operatorCellSide_mul]
  rw [he, pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (smoothrateMesh_inv_pow_le d k hk i) (by positivity)

/-- The factor `(1+i)^2` is absorbed into the faster mesh-error exponent. -/
theorem exists_smoothrate_mesh_error (d : ℕ) (hd : 0 < d) (M : ℕ+)
    (k : ℝ) (hk : 0 < k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ,
      (1 + (i : ℝ)) ^ 2 * (operatorCellSide M (smoothrateMesh d k hk.le i)) ^ (5 / 8 : ℝ) ≤
        B * (2 : ℝ) ^ (-k * (i : ℝ) / (24 * (d : ℝ))) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let b := k / (16 * (d : ℝ))
  have hb : 0 < b := div_pos hk (by positivity)
  obtain ⟨B, hB, hbound⟩ := exists_smoothrate_absorb_polynomial hb
  let C := ((3 : ℝ) ^ ((M : ℕ) + 1)) ^ (5 / 8 : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro i
  let e := -k * (i : ℝ) / (24 * (d : ℝ))
  let p := (1 + (i : ℝ)) ^ 2
  have hδ := Real.rpow_le_rpow
    (operatorCellSide_pos M (smoothrateMesh d k hk.le i)).le
    (operatorCellSide_le_of_mesh d M k hk.le i) (by norm_num : (0 : ℝ) ≤ 5 / 8)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hδ
  have he : -k * (i : ℝ) / (6 * (d : ℝ)) * (5 / 8) = -b * (i : ℝ) + e := by
    dsimp only [b, e]
    field_simp
    ring
  rw [he, Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hδ
  calc
    _ ≤ p * (C * ((2 : ℝ) ^ (-b * (i : ℝ)) * (2 : ℝ) ^ e)) :=
      mul_le_mul_of_nonneg_left hδ (sq_nonneg _)
    _ = C * (p * (2 : ℝ) ^ (-b * (i : ℝ))) * (2 : ℝ) ^ e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound i) hC) (Real.rpow_nonneg (by norm_num) _)

theorem smoothrate_matrix_rate_le (d : ℕ) (hd : 0 < d) (k : ℝ) (hk : 0 ≤ k) (i : ℕ) :
    (2 : ℝ) ^ (-k * (i : ℝ) / 4) ≤ (2 : ℝ) ^ (-k * (i : ℝ) / (24 * (d : ℝ))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have hh : (4 : ℝ) ≤ 24 * (d : ℝ) := by linarith only [hd']
  rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (mul_nonneg hk (Nat.cast_nonneg i)) (by norm_num) hh

/-- Conversion from the block rate to the source exponent of the viscosity. -/
theorem smoothrate_block_rate_le {d : ℕ} (hd : 0 < d) (k : ℝ) (hk : 0 ≤ k) (i : ℕ)
    {nu : ℝ} (hnu : nu ∈ Icc ((2 : ℝ) ^ (-(i : ℤ) - 1)) ((2 : ℝ) ^ (-(i : ℤ)))) :
    (2 : ℝ) ^ (-k * (i : ℝ) / (24 * (d : ℝ))) ≤
      (2 : ℝ) ^ (k / (24 * (d : ℝ))) * nu ^ (k / (24 * (d : ℝ))) := by
  let ρ := k / (24 * (d : ℝ))
  have hρ : 0 ≤ ρ := div_nonneg hk (by positivity)
  have hm := Real.rpow_le_rpow (zpow_pos zero_lt_two (-(i : ℤ) - 1)).le hnu.1 hρ
  have hEq : -k * (i : ℝ) / (24 * (d : ℝ)) = ρ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * ρ := by
    push_cast
    dsimp only [ρ]
    ring
  rw [hEq, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_intCast]
  exact mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (by norm_num) _)

end SpontaneousStochasticity.Smoothrate
