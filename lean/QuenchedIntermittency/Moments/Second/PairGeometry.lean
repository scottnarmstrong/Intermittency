module

public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Variance.Main.Cells
import IntermittentField.Exponents.Oscillation.Sum.Count
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Variance.Main.Child
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lattice multiplicities and decay of the pair classes -/

public section

open Homogenization AnomalousScaling IntermittentField

open scoped ENNReal

namespace QuenchedIntermittency

/-- A cube of scale `s + r` contains at most `3^(d*r)` centres of a
scale-`s` lattice, including when the lattice scale is negative. -/
theorem qisecond_lattice_degree {d : ℕ} {S : Set (Fin d → ℤ)} [Fintype S]
    (s : ℤ) (r : ℕ) (a : Fin d → ℤ) :
    ((Finset.univ : Finset S).filter
      (fun b ↦ ‖latticePt s a - latticePt s b.1‖ < (3 : ℝ) ^ (s + (r : ℤ)) / 2)).card ≤ 3 ^ (d * r) := by
  classical
  let T := (Finset.univ : Finset S).filter
    (fun b ↦ ‖latticePt s a - latticePt s b.1‖ < (3 : ℝ) ^ (s + (r : ℤ)) / 2)
  let e : S ↪ (Fin d → ℤ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hcard : (T.map e).card ≤ 3 ^ (d * r) := by
    apply exosc_card_le_of_close r 0 a
    intro b hb j
    obtain ⟨b', hb', hval⟩ := Finset.mem_map.mp hb
    change b'.1 = b at hval
    rw [← hval]
    have H := (Finset.mem_filter.mp (show b' ∈ T from hb')).2
    have Hcoord := (norm_le_pi_norm (latticePt s a - latticePt s b'.1) j).trans_lt H
    simp only [Pi.sub_apply, latticePt, Pi.smul_apply, smul_eq_mul, ← mul_sub, Real.norm_eq_abs,
      abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) _)] at Hcoord
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, mul_div_assoc] at Hcoord
    have Hsmall := lt_of_mul_lt_mul_left Hcoord (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s)
    simp only [pow_zero, one_mul, add_zero]
    have hr : 2 * |(a j : ℝ) - b'.1 j| < (3 : ℝ) ^ r := by linarith only [Hsmall]
    exact_mod_cast hr
  simpa only [Finset.card_map] using hcard

/-- A fine-cell centre differs from its parent centre by less than half the
side length of the parent cube. -/
theorem qisecond_fine_dist {d : ℕ} {n s m : ℤ} (hns : n ≤ s) (hsm : s ≤ m)
    (a : cellIndex d s m) (b : cellIndex d n s) :
    ‖latticePt n (crvar2Equiv hns hsm (a, b)).1 - latticePt s a.1‖ < (3 : ℝ) ^ s / 2 := by
  rw [crvar2Equiv_val hns hsm, crvar2_latticePt_fine n s a.1 b.1 hns, add_sub_cancel_left]
  simpa only [sub_zero] using mem_cube_iff_norm_sub_lt.mp (ivcells_mem_cellIndex.mp b.2)

/-- After multiplying by the oscillation growth allowance, the fraction of
window pairs in class `k` decays geometrically. -/
theorem qisecond_geometric_weight (d h k N : ℕ) (hd : 2 ≤ d) (hh : 1 ≤ h)
    (hN : N ≤ 3 ^ (d * ((k + 1) * h))) (hN' : N ≤ 3 ^ (d * (2 * h))) :
    (N : ℝ≥0∞) * ((3 ^ (d * ((k + 1) * h)) : ℕ) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((3 : ℝ) ^ (k + 1)) ≤ 27 * ENNReal.ofReal ((1 / 3 : ℝ) ^ k) := by
  let b : ℝ := 3 ^ (d * ((k + 1) * h))
  have hb : 0 < b := by dsimp [b]; positivity
  have hdiv : (N : ℝ) / b * 3 ^ (k + 1) ≤ 27 * (1 / 3 : ℝ) ^ k := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_div_iff₀ hb (by positivity : 0 < (3 : ℝ) ^ k), mul_assoc, ← pow_add]
    cases k with
    | zero =>
      have hN₀ : (N : ℝ) ≤ b := by dsimp [b]; exact_mod_cast hN
      norm_num
      linarith
    | succ k =>
      have hN₀ : (N : ℝ) ≤ (3 : ℝ) ^ (d * (2 * h)) := by exact_mod_cast hN'
      have hdh : 2 ≤ d * h := hd.trans (Nat.le_mul_of_pos_right _ (by omega))
      have hexp : d * (2 * h) + (k + 1 + 1 + (k + 1)) ≤ 3 + d * ((k + 1 + 1) * h) := by
        have hprod := Nat.mul_le_mul_right k hdh
        nlinarith only [hprod]
      calc
        _ ≤ (3 : ℝ) ^ (d * (2 * h)) * 3 ^ (k + 1 + 1 + (k + 1)) :=
          mul_le_mul_of_nonneg_right hN₀ (by positivity)
        _ ≤ _ := by
          rw [← pow_add, show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) hexp
  have hn : ENNReal.ofReal b = ((3 ^ (d * ((k + 1) * h)) : ℕ) : ℝ≥0∞) := by
    dsimp [b]; simp only [Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_ofNat]
  simpa only [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ) * b⁻¹),
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_inv_of_pos hb, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27), ENNReal.ofReal_ofNat, hn] using
      ENNReal.ofReal_le_ofReal hdiv

/-- At depth at least four blocks, the terminal class has small enough
relative size to absorb the depth factor in the doubled-order moment. -/
theorem qisecond_terminal_weight (d h t : ℕ) (hh : 2 ≤ h) (ht : 4 * h ≤ t) :
    (((3 ^ (d * (2 * h)) : ℕ) : ℝ≥0∞)) *
      ((3 ^ (d * (t - 2)) : ℕ) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * t / 4)) ≤ 1 := by
  have ht₂ : 2 ≤ t := by omega
  have ht' : 2 * (h : ℝ) + (t : ℝ) / 4 ≤ (t : ℝ) - 2 := by
    have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have ht' : 4 * (h : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have he := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg d)
  have he' : ((d * (2 * h) : ℕ) : ℝ) + (d : ℝ) * t / 4 ≤ ((d * (t - 2) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub ht₂]
    linarith only [he]
  have hT : (3 : ℝ) ^ (d * (2 * h)) * 3 ^ ((d : ℝ) * t / 4) ≤ 3 ^ (d * (t - 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (3 : ℝ) (d * (t - 2)), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he'
  have hreal : (3 : ℝ) ^ (d * (2 * h)) * (3 ^ (d * (t - 2)))⁻¹ *
      3 ^ ((d : ℝ) * t / 4) ≤ 1 := by
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact hT
  simpa only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤
      (3 : ℝ) ^ (d * (2 * h)) * (3 ^ (d * (t - 2)))⁻¹),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (d * (2 * h))),
    ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 3 ^ (d * (t - 2))),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one, Nat.cast_pow, Nat.cast_ofNat] using ENNReal.ofReal_le_ofReal hreal

/-- The factor left after summing the geometric estimates is at most `54`. -/
theorem qisecond_geometric_sum (K : ℕ) :
    (∑ k : Fin K, (27 : ℝ≥0∞) * ENNReal.ofReal ((1 / 3 : ℝ) ^ k.1)) ≤ 54 := by
  rw [← Finset.mul_sum, show (54 : ℝ≥0∞) = 27 * 2 by norm_num]
  apply mul_le_mul' le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  rw [Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by norm_num) (by norm_num) k).trans
    (sum_geometric_two_le K)

end QuenchedIntermittency
