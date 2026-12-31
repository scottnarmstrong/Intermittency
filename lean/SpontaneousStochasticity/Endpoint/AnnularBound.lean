module

public import SpontaneousStochasticity.Endpoint.Logarithmic
public import SpontaneousStochasticity.Endpoint.WeightedSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The uniform logarithmically weighted dyadic square bound -/

public section

namespace SpontaneousStochasticity.Endpoint

open scoped ENNReal

/-- The common majorant of both Fourier multipliers in the piece estimate. -/
@[expose] noncomputable def pieceMajorant (s : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (s * (n : ℝ)) * min ((2 : ℝ)⁻¹ ^ n * r) (((2 : ℝ)⁻¹ ^ n * r) ^ (2 : ℕ))⁻¹

private theorem pieceMajorant_nonneg (s : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ pieceMajorant s n r := by
  unfold pieceMajorant
  positivity

private theorem lag_eq_of_le {n j : ℕ} (h : j ≤ n) :
    (endpointLag n j : ℝ) = (n : ℝ) - (j : ℝ) := by
  unfold endpointLag
  have hh : (0 : ℤ) ≤ n - (j : ℤ) := by omega
  exact_mod_cast Int.natAbs_of_nonneg hh

private theorem lag_comm (n j : ℕ) : endpointLag n j = endpointLag j n := by
  unfold endpointLag
  rw [← Int.natAbs_neg ((n : ℤ) - (j : ℤ)), neg_sub]

private theorem piece_annular {s r : ℝ} (hs : 0 ≤ s)
    {j : ℕ} (hlo : j = 0 ∨ (2 : ℝ) ^ j ≤ r) (hhi : r < (2 : ℝ) ^ (j + 1))
    (n : ℕ) :
    pieceMajorant s n r ≤ 2 * (2 : ℝ) ^ (s * (j : ℝ)) *
      (2 : ℝ) ^ (-(1 - s) * (endpointLag n j : ℝ)) := by
  have hsc : ((2 : ℝ)⁻¹ ^ n * r) = r / (2 : ℝ) ^ n := by rw [inv_pow, div_eq_mul_inv, mul_comm]
  unfold pieceMajorant
  rw [hsc]
  rcases le_or_gt j n with hjn | hnj
  · rw [lag_eq_of_le hjn]
    calc
      _ ≤ (2 : ℝ) ^ (s * (n : ℝ)) * ((2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
          (div_le_div_of_nonneg_right hhi.le (by positivity))) (by positivity)
      _ = _ := by
        have hp : (2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ n =
            (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) - (n : ℝ)) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
        rw [hp, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hh : (2 : ℝ) * (2 : ℝ) ^ (s * (j : ℝ)) =
            (2 : ℝ) ^ (1 + s * (j : ℝ)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
        rw [hh, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
  · have hlo' := hlo.resolve_left (by omega)
    rw [lag_comm, lag_eq_of_le hnj.le]
    have hpos : 0 < (2 : ℝ) ^ j / (2 : ℝ) ^ n := by positivity
    have hdiv := div_le_div_of_nonneg_right hlo' (by positivity : 0 ≤ (2 : ℝ) ^ n)
    have hInv : ((r / (2 : ℝ) ^ n) ^ (2 : ℕ))⁻¹ ≤
        (((2 : ℝ) ^ j / (2 : ℝ) ^ n) ^ (2 : ℕ))⁻¹ :=
      inv_le_inv₀ (pow_pos (hpos.trans_le hdiv) _) (pow_pos hpos _) |>.mpr
        (pow_le_pow_left₀ hpos.le hdiv 2)
    calc
      _ ≤ (2 : ℝ) ^ (s * (n : ℝ)) * (((2 : ℝ) ^ j / (2 : ℝ) ^ n) ^ (2 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hInv) (by positivity)
      _ = (2 : ℝ) ^ (s * (j : ℝ)) * (2 : ℝ) ^ (-(s + 2) * ((j : ℝ) - (n : ℝ))) := by
        have hp : (2 : ℝ) ^ j / (2 : ℝ) ^ n =
            (2 : ℝ) ^ ((j : ℝ) - (n : ℝ)) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
        rw [hp, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
      _ ≤ _ := by
        have hn : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hnj.le
        have hle : -(s + 2) * ((j : ℝ) - n) ≤ -(1 - s) * ((j : ℝ) - n) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hn)
        calc
          _ ≤ (2 : ℝ) ^ (s * (j : ℝ)) * (2 : ℝ) ^ (-(1 - s) * ((j : ℝ) - (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle) (by positivity)
          _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem annular_weight {s r : ℝ} (hs : 0 ≤ s) {j : ℕ} (hr : 0 ≤ r)
    (hlo : j = 0 ∨ (2 : ℝ) ^ j ≤ r) (hhi : r < (2 : ℝ) ^ (j + 1)) :
    ((2 : ℝ) ^ (s * (j : ℝ))) ^ (2 : ℕ) / Real.sqrt (1 + (j : ℝ)) ≤
      Real.sqrt (Real.log (Real.exp 1 + 1) + Real.log 2) * endpointFourierWeight (2 * (1 - s)) r := by
  let D := Real.log (Real.exp 1 + 1) + Real.log 2
  have hD₁ : 0 ≤ Real.log (Real.exp 1 + 1) := Real.log_nonneg (by
    linarith [Real.one_le_exp (show 0 ≤ (1 : ℝ) by norm_num)])
  have hD₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : Real.log (Real.exp 1 + r) ≤ D * (1 + (j : ℝ)) := by
    have hpow : 1 ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ Real.log ((Real.exp 1 + 1) * (2 : ℝ) ^ (j + 1)) := by
        apply Real.log_le_log (by positivity)
        rw [add_mul, one_mul]
        exact add_le_add (le_mul_of_one_le_right (Real.exp_pos _).le hpow) hhi.le
      _ = Real.log (Real.exp 1 + 1) + (1 + (j : ℝ)) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ _ := by
        dsimp [D]
        nlinarith only [mul_nonneg hD₁ (Nat.cast_nonneg (α := ℝ) j)]
  have hw : ((2 : ℝ) ^ (s * (j : ℝ))) ^ (2 : ℕ) ≤ (1 + r ^ (2 : ℕ)) ^ s := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show s * (j : ℝ) * ((2 : ℕ) : ℝ) = (j : ℝ) * 2 * s by norm_num; ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
    apply Real.rpow_le_rpow (by positivity) _ hs
    have hpow : ((2 : ℝ) ^ j) ^ (2 : ℝ) = ((2 : ℝ) ^ j) ^ (2 : ℕ) := by
      exact_mod_cast Real.rpow_natCast ((2 : ℝ) ^ j) 2
    rw [hpow]
    rcases hlo with rfl | hj
    · simpa only [pow_zero, one_pow] using le_add_of_nonneg_right (sq_nonneg r)
    · exact (pow_le_pow_left₀ (by positivity) hj 2).trans (le_add_of_nonneg_left zero_le_one)
  have hLogPos : 0 < Real.log (Real.exp 1 + r) :=
    Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) (le_add_of_nonneg_right hr))
  have hsqrt := Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_mul (add_nonneg hD₁ hD₂)] at hsqrt
  unfold endpointFourierWeight
  rw [show (1 - 2 * (1 - s) / 2 : ℝ) = s by ring, ← mul_div_assoc]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hLogPos)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  calc
    _ ≤ ((2 : ℝ) ^ (s * (j : ℝ))) ^ (2 : ℕ) * (Real.sqrt D * Real.sqrt (1 + (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- The weighted square of the common multiplier envelope is dominated pointwise
by a finite multiple of the endpoint Fourier weight. -/
theorem exists_pieceMajorant_square_sum_le {gamma : ℝ}
    (hg : 0 < gamma) (hg' : gamma ≤ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ r : ℝ, 0 ≤ r →
      (∑' n : ℕ, ENNReal.ofReal
        (pieceMajorant (1 - gamma / 2) n r ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ)))) ≤
        C * ENNReal.ofReal (endpointFourierWeight gamma r) := by
  let s := 1 - gamma / 2
  have hs : 0 ≤ s := by dsimp [s]; linarith
  let K (z : ℤ) : ℝ := (1 + (z.natAbs : ℝ)) * (2 : ℝ) ^ (-gamma * (z.natAbs : ℝ))
  have hK : Summable K := by
    let a : ℝ := (2 : ℝ) ^ (-gamma)
    have ha : ‖a‖ < 1 := by
      rw [Real.norm_of_nonneg (by dsimp [a]; positivity)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hg)
    have hseq : Summable (fun n : ℕ => (1 + (n : ℝ)) * a ^ n) := by
      simp only [add_mul, one_mul]
      exact (summable_geometric_of_norm_lt_one ha).add (by
        simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 ha)
    have hK' (z : ℤ) : K z = (1 + (z.natAbs : ℝ)) * a ^ z.natAbs := by
      simp only [K, a, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    apply Equiv.intEquivNatSumNat.symm.summable_iff.mp
    refine Summable.sum _ ?_ ?_
    · have hnat (n : ℕ) : (Int.ofNat n).natAbs = n := rfl
      simpa only [Function.comp_def, hK', Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
        Sum.elim_inl, hnat] using hseq
    · simpa only [Function.comp_def, hK', Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
        Sum.elim_inr, Int.natAbs_negSucc] using (summable_nat_add_iff 1).mpr hseq
  let C₀ := ∑' z : ℤ, ENNReal.ofReal (K z)
  let D := Real.sqrt (Real.log (Real.exp 1 + 1) + Real.log 2)
  refine ⟨ENNReal.ofReal (4 * D) * C₀, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    hK.tsum_ofReal_lt_top, fun r hr => ?_⟩
  have hAnn : ∃ j : ℕ, (j = 0 ∨ (2 : ℝ) ^ j ≤ r) ∧ r < (2 : ℝ) ^ (j + 1) := by
    by_cases hr1 : 1 ≤ r
    · obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near hr1 (by norm_num : (1 : ℝ) < 2)
      exact ⟨j, Or.inr h₁, h₂⟩
    · exact ⟨0, Or.inl rfl, by norm_num; exact (lt_of_not_ge hr1).trans (by norm_num)⟩
  obtain ⟨j, hj, hj'⟩ := hAnn
  have hwt := annular_weight hs hr hj hj'
  rw [show 2 * (1 - s) = gamma by dsimp [s]; ring] at hwt
  have hD (n : ℕ) : Real.sqrt (1 + (j : ℝ)) ≤
      (1 + (endpointLag n j : ℝ)) * Real.sqrt (1 + (n : ℝ)) := by
    have H : (j : ℝ) ≤ (n : ℝ) + endpointLag n j := by
      rcases le_or_gt j n with h | h
      · rw [lag_eq_of_le h]
        have h' : (j : ℝ) ≤ n := by exact_mod_cast h
        linarith
      · rw [lag_comm, lag_eq_of_le h.le]
        ring_nf
        exact le_rfl
    have hbase : 1 + (j : ℝ) ≤ (1 + (endpointLag n j : ℝ)) * (1 + (n : ℝ)) := by
      nlinarith only [H, mul_nonneg (Nat.cast_nonneg (α := ℝ) (endpointLag n j))
        (Nat.cast_nonneg (α := ℝ) n)]
    refine (Real.sqrt_le_sqrt hbase).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h1 : 1 ≤ (1 + (endpointLag n j : ℝ)) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hpoint (n : ℕ) :
      pieceMajorant s n r ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ)) ≤
        ((4 * D) * endpointFourierWeight gamma r) * K ((n : ℤ) - j) := by
    let R := (2 : ℝ) ^ (s * (j : ℝ))
    let P := (2 : ℝ) ^ (-(1 - s) * (endpointLag n j : ℝ))
    have hgK : 0 ≤ K ((n : ℤ) - j) := by dsimp [K]; positivity
    have he : P ^ (2 : ℕ) * (1 + (endpointLag n j : ℝ)) = K ((n : ℤ) - j) := by
      rw [mul_comm]
      unfold K P endpointLag s
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2
      push_cast
      ring
    have hratio : (Real.sqrt (1 + (n : ℝ)))⁻¹ ≤
        (1 + (endpointLag n j : ℝ)) / Real.sqrt (1 + (j : ℝ)) := by
      apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (hD n)
    calc
      _ ≤ (2 * R * P) ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ)) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (pieceMajorant_nonneg s n hr) (piece_annular hs hj hj' n) 2)
          (Real.sqrt_nonneg _)
      _ ≤ (2 * R * P) ^ (2 : ℕ) * ((1 + (endpointLag n j : ℝ)) /
          Real.sqrt (1 + (j : ℝ))) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
      _ = 4 * (R ^ (2 : ℕ) / Real.sqrt (1 + (j : ℝ))) * K ((n : ℤ) - j) := by
        rw [← he]
        ring
      _ ≤ _ := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt (by norm_num : (0 : ℝ) ≤ 4)) hgK
  have hweight : 0 ≤ endpointFourierWeight gamma r := by unfold endpointFourierWeight; positivity
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (4 * D) * ENNReal.ofReal (endpointFourierWeight gamma r) *
        ENNReal.ofReal (K ((n : ℤ) - j)) :=
      ENNReal.tsum_le_tsum fun n => by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * D),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity : 0 ≤ 4 * D) hweight)]
        exact ENNReal.ofReal_le_ofReal (hpoint n)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, mul_right_comm]
      apply mul_le_mul_left _ _
      apply mul_le_mul_right _ _
      exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => (n : ℤ) - j) (by
        intro a b hab
        change (a : ℤ) - (j : ℤ) = (b : ℤ) - (j : ℤ) at hab
        omega) (fun z => ENNReal.ofReal (K z))

end SpontaneousStochasticity.Endpoint
