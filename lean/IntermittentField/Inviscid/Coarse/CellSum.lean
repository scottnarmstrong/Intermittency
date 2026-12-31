module

public import AnomalousScaling.Frozen.Defs.cellIndex
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Prelim.HomogDet.Besov

/-!
# The sum over the cells of `𝒞_n(D)`, `n ≤ 0` (Lemma 7.2)

`∑_{n ≤ 0} |𝒞_n(D)| · (2 · 3^{(a-γ)n})^b ≤ 2^b · 3/2` when `(a-γ) b ≥ d + 1`: the final geometric
sum of 07:146-148, where `|𝒞_n(D)| = 3^{-dn}`.
-/

public section

open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

theorem ivcoarse_cellSum (d : ℕ) {γ a b : ℝ} (hb : 1 ≤ b) (hab : (d + 1 : ℝ) ≤ (a - γ) * b)
    (c : ℝ) (hc : 0 ≤ c) :
    ∑' i : (Σ n : {n : ℤ // n ≤ 0}, ↥(cellIndex d n.1 0)),
        ENNReal.ofReal (2 * (3 : ℝ) ^ ((a - γ) * (i.1.1 : ℝ))) ^ b * ENNReal.ofReal c ≤
      ENNReal.ofReal (2 ^ b * c) * (1 - ENNReal.ofReal (1 / 3))⁻¹ := by
  have hb0' : (0 : ℝ) ≤ b := by linarith
  rw [ENNReal.tsum_sigma']
  have hinner : ∀ n : {n : ℤ // n ≤ 0}, ∑' z : ↥(cellIndex d n.1 0),
      ENNReal.ofReal (2 * (3 : ℝ) ^ ((a - γ) * (n.1 : ℝ))) ^ b * ENNReal.ofReal c =
      ENNReal.ofReal ((3 : ℝ) ^ (d * (0 - n.1).toNat) *
        ((2 * (3 : ℝ) ^ ((a - γ) * (n.1 : ℝ))) ^ b * c)) := by
    intro n
    have := (finite_cellIndex_of_le (d := d) n.2).fintype
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow n.2, nsmul_eq_mul,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hb0', ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_pow (by norm_num)]
    simp
  simp_rw [hinner]
  let e : ℕ ≃ {n : ℤ // n ≤ 0} :=
    ⟨fun m ↦ ⟨-(m : ℤ), by omega⟩, fun n ↦ (-n.1).toNat,
      fun m ↦ by simp, fun n ↦ Subtype.ext (by simp only; have := n.2; omega)⟩
  rw [← Equiv.tsum_eq e]
  have hterm : ∀ m : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (d * (0 - (e m).1).toNat) *
      ((2 * (3 : ℝ) ^ ((a - γ) * ((e m).1 : ℝ))) ^ b * c)) ≤
      ENNReal.ofReal (2 ^ b * c) * ENNReal.ofReal (1 / 3) ^ m := by
    intro m
    have h1 : (0 - (e m).1).toNat = m := by simp [e]
    have h2 : (((e m).1 : ℤ) : ℝ) = -(m : ℝ) := by simp [e]
    rw [h1, h2, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (3 : ℝ) ^ (d * m) = (3 : ℝ) ^ ((d * m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    have h4 : (2 * (3 : ℝ) ^ ((a - γ) * -(m : ℝ))) ^ b =
        2 ^ b * (3 : ℝ) ^ (-((a - γ) * b * m)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
      congr 2
      ring
    have h5 : (3 : ℝ) ^ ((d * m : ℕ) : ℝ) * (3 : ℝ) ^ (-((a - γ) * b * m)) ≤ (1 / 3) ^ m := by
      rw [← Real.rpow_add (by norm_num), one_div, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [h3, h4]
    calc (3 : ℝ) ^ ((d * m : ℕ) : ℝ) * (2 ^ b * (3 : ℝ) ^ (-((a - γ) * b * m)) * c)
        = 2 ^ b * c * ((3 : ℝ) ^ ((d * m : ℕ) : ℝ) * (3 : ℝ) ^ (-((a - γ) * b * m))) := by ring
      _ ≤ 2 ^ b * c * (1 / 3) ^ m := by
          gcongr
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
end IntermittentField
