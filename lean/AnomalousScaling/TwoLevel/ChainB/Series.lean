module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The exchange of the sums in the fractional bound

AZ `sections/09-two-levels.tex:202`: the bounds on the oscillations at the scales `i' ≤ i` are
summed with the weights `3^{2s(i-i')}` and the two sums are exchanged.
-/

public section

open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- The geometric series of the exchange: the weights are `3^{-3 (m - m₀ - 2)_+ / 2}`. -/
private theorem chain_exists_series_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : ℕ → ℝ≥0∞) (m₀ : ℕ),
      ∑' t : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ t *
          (μ (m₀ + t + 1) +
            ∑ m ∈ Finset.range (m₀ + t + 1), ENNReal.ofReal ((3 : ℝ) ^ (2 - (m : ℤ))) * μ m) ≤
        ENNReal.ofReal C *
          ∑' m : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (m - m₀ - 2) * μ m := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0∞, q = ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ))) := ⟨_, rfl⟩
  have hq1 : q < 1 := hq ▸ ENNReal.ofReal_lt_one.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  rw [← hq]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, K = 1 + 9 * (1 - q)⁻¹ := ⟨_, rfl⟩
  have hKtop : K ≠ ⊤ := hK ▸ ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
    ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne')⟩
  have hK0 : K ≠ 0 := hK ▸ (zero_lt_one.trans_le le_self_add).ne'
  refine ⟨K.toReal, ENNReal.toReal_pos hK0 hKtop, fun μ m₀ ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hKtop, hK, add_mul, one_mul]
  simp only [mul_add, Finset.mul_sum]
  rw [ENNReal.tsum_add]
  refine add_le_add ?_ ?_
  · have h : ∀ t : ℕ, q ^ t * μ (m₀ + t + 1) ≤
        q ^ (m₀ + t + 1 - m₀ - 2) * μ (m₀ + t + 1) := fun t ↦
      mul_le_mul' (pow_le_pow_of_le_one zero_le hq1.le (by lia)) le_rfl
    exact (ENNReal.tsum_le_tsum h).trans (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun t ↦ m₀ + t + 1) (fun x y hxy ↦ by simpa using hxy)
      fun m ↦ q ^ (m - m₀ - 2) * μ m)
  · have hswap : ∑' t : ℕ, ∑ m ∈ Finset.range (m₀ + t + 1),
          q ^ t * (ENNReal.ofReal ((3 : ℝ) ^ (2 - (m : ℤ))) * μ m) =
        ∑' m : ℕ, (ENNReal.ofReal ((3 : ℝ) ^ (2 - (m : ℤ))) * μ m) *
          ∑' t : ℕ, if m - m₀ ≤ t then q ^ t else 0 := by
      have h : ∀ t : ℕ, ∑ m ∈ Finset.range (m₀ + t + 1),
            q ^ t * (ENNReal.ofReal ((3 : ℝ) ^ (2 - (m : ℤ))) * μ m) =
          ∑' m : ℕ, (ENNReal.ofReal ((3 : ℝ) ^ (2 - (m : ℤ))) * μ m) *
            (if m - m₀ ≤ t then q ^ t else 0) := fun t ↦ by
        rw [tsum_eq_sum (s := Finset.range (m₀ + t + 1)) fun m hm ↦ by
          rw [Finset.mem_range] at hm
          rw [ite_eq_right (by lia), mul_zero]]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [ite_eq_left (by lia), mul_comm]
      exact (tsum_congr h).trans
        (ENNReal.tsum_comm.trans (tsum_congr fun m ↦ ENNReal.tsum_mul_left))
    have hgeo : ∀ N : ℕ, ∑' t : ℕ, (if N ≤ t then q ^ t else 0) = q ^ N * (1 - q)⁻¹ := fun N ↦ by
      have hinj : Function.Injective fun u : ℕ ↦ N + u := add_right_injective N
      have hsupp : (Function.support fun t : ℕ ↦ if N ≤ t then q ^ t else 0) ⊆
          Set.range fun u : ℕ ↦ N + u := fun t ht ↦ by
        by_cases h : N ≤ t
        · exact ⟨t - N, Nat.add_sub_cancel' h⟩
        · exact absurd (ite_eq_right h) ht
      have e : ∀ u : ℕ, (if N ≤ N + u then q ^ (N + u) else 0) = q ^ N * q ^ u := fun u ↦ by
        rw [ite_eq_left (Nat.le_add_right _ _), pow_add]
      exact (hinj.tsum_eq hsupp).symm.trans ((tsum_congr e).trans
        (ENNReal.tsum_mul_left.trans (congrArg _ (ENNReal.tsum_geometric q))))
    rw [hswap, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun m ↦ ?_
    rw [hgeo]
    have h9 : ENNReal.ofReal ((3 : ℝ) ^ (2 - (m : ℤ))) ≤ 9 := by
      rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
        (by lia : 2 - (m : ℤ) ≤ 2)).trans_eq ?_
      norm_num
    have hqm : q ^ (m - m₀) ≤ q ^ (m - m₀ - 2) :=
      pow_le_pow_of_le_one zero_le hq1.le (by lia)
    calc ENNReal.ofReal ((3 : ℝ) ^ (2 - (m : ℤ))) * μ m * (q ^ (m - m₀) * (1 - q)⁻¹)
        ≤ 9 * μ m * (q ^ (m - m₀ - 2) * (1 - q)⁻¹) :=
          mul_le_mul' (mul_le_mul' h9 le_rfl) (mul_le_mul' hqm le_rfl)
      _ = 9 * (1 - q)⁻¹ * (q ^ (m - m₀ - 2) * μ m) := by ring

/-- The summation of `09:202`: the oscillations `μ l = M̄_l²` on the scales `i - n`. -/
theorem chain_exists_scales_le {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k i : ℤ) (μ T : ℤ → ℝ≥0∞),
      (∀ l ≤ k, T l = ENNReal.ofReal ((3 : ℝ) ^ (2 * (l - k))) *
        (μ (l + 1) + ∑ t ∈ Finset.Ioc (l + 1) (k + 2), ENNReal.ofReal ((3 : ℝ) ^ (t - k)) * μ t)) →
      (∀ l, k < l → T l = μ (k + 2)) →
      ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) * T (i - n) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (2 * min (s * ((i : ℝ) - k)) ((i : ℝ) - k))) *
          ∑' n : ℕ, ENNReal.ofReal
              ((3 : ℝ) ^ (-(3 / 2) * max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
            μ (k + 2 - n) := by
  obtain ⟨C0, hC0, hser⟩ := chain_exists_series_le
  have hr1 : (1 : ℝ) < (3 : ℝ) ^ (2 * s) :=
    Real.one_lt_rpow (by norm_num) (mul_pos two_pos hs)
  have hr10 : 0 < (3 : ℝ) ^ (2 * s) - 1 := sub_pos.2 hr1
  refine ⟨((3 : ℝ) ^ (2 * s) - 1)⁻¹ + C0, add_pos (inv_pos.2 hr10) hC0,
    fun k i μ T hT1 hT2 ↦ ?_⟩
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, (N0 : ℤ) = i - min k i :=
    ⟨(i - min k i).toNat, Int.toNat_of_nonneg (by lia)⟩
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, (m0 : ℤ) = k - min k i :=
    ⟨(k - min k i).toNat, Int.toNat_of_nonneg (by lia)⟩
  have hN0r : (N0 : ℝ) = (i : ℝ) - (min k i : ℤ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) hN0
    rwa [Int.cast_natCast, Int.cast_sub] at h
  have hm0r : (m0 : ℝ) = (k : ℝ) - (min k i : ℤ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) hm0
    rwa [Int.cast_natCast, Int.cast_sub] at h
  -- the exponent of the prefactor
  have hP : min (s * ((i : ℝ) - k)) ((i : ℝ) - k) = s * N0 - m0 := by
    rcases le_total k i with h | h
    · have hr : (k : ℝ) ≤ i := Int.cast_le.2 h
      have h0 : s * ((i : ℝ) - k) ≤ (i : ℝ) - k :=
        mul_le_of_le_one_left (sub_nonneg.2 hr) (hs4.trans (by norm_num))
      rw [min_eq_left h0, hN0r, hm0r, min_eq_left h]
      ring
    · have hr : (i : ℝ) ≤ k := Int.cast_le.2 h
      have h0 : (i : ℝ) - k ≤ s * ((i : ℝ) - k) := by
        have := mul_le_mul_of_nonpos_right (hs4.trans (by norm_num : (1 : ℝ) / 4 ≤ 1))
          (sub_nonpos.2 hr)
        rwa [one_mul] at this
      rw [min_eq_right h0, hN0r, hm0r, min_eq_right h]
      ring
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0∞, q = ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ' : ℕ → ℝ≥0∞, μ' = fun n : ℕ ↦ μ (k + 2 - n) := ⟨_, rfl⟩
  have hweight : ∀ n : ℕ, ENNReal.ofReal
        ((3 : ℝ) ^ (-(3 / 2) * max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
        μ (k + 2 - n) = q ^ (n - m0 - 2) * μ' n := fun n ↦ by
    have e : max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0 = ((n - m0 - 2 : ℕ) : ℝ) := by
      have e1 : ((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n) = (n : ℝ) - m0 - 2 := by
        rw [hm0r]
        ring
      rw [e1]
      rcases le_total (m0 + 2) n with h | h
      · have hr : (m0 : ℝ) + 2 ≤ n := by exact_mod_cast h
        rw [max_eq_left (by linarith only [hr]), Nat.sub_sub, Nat.cast_sub h]
        push_cast
        ring
      · have hr : (n : ℝ) ≤ m0 + 2 := by exact_mod_cast h
        rw [max_eq_right (by linarith only [hr]), Nat.sub_sub, Nat.sub_eq_zero_of_le h,
          Nat.cast_zero]
    rw [e, hμ', hq, Real.rpow_mul_natCast zero_le_three,
      ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_three _)]
  rw [tsum_congr hweight]
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0∞, S = ∑' n : ℕ, q ^ (n - m0 - 2) * μ' n := ⟨_, rfl⟩
  rw [← hS, hP]
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (3 : ℝ) ^ (2 * (s * N0 - m0)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hPdef ▸ Real.rpow_nonneg zero_le_three _
  rw [← hPdef]
  have hsplit := ENNReal.summable.sum_add_tsum_nat_add'
    (f := fun n : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) * T (i - n)) (k := N0)
  rw [← hsplit, add_mul, ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hr10.le) hP0)
    (mul_nonneg hC0.le hP0), add_mul]
  refine add_le_add ?_ ?_
  · -- the scales above `k`
    rcases Nat.eq_zero_or_pos N0 with h0 | h0
    · rw [h0, Finset.sum_range_zero]
      exact zero_le
    have hm00 : m0 = 0 := by lia
    have hterm : ∀ n ∈ Finset.range N0,
        ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) * T (i - n) =
          ENNReal.ofReal (((3 : ℝ) ^ (2 * s)) ^ n) * μ' 0 := fun n hn ↦ by
      rw [Finset.mem_range] at hn
      rw [hT2 (i - n) (by lia), hμ', Real.rpow_mul_natCast zero_le_three]
      simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ pow_nonneg (zero_le_one.trans hr1.le) n]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
    · have ePN : P = ((3 : ℝ) ^ (2 * s)) ^ N0 := by
        rw [hPdef, hm00, Nat.cast_zero, sub_zero, ← mul_assoc, Real.rpow_mul_natCast zero_le_three]
      rw [geom_sum_eq hr1.ne', ePN, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hr10.le
    · rw [hS]
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
      simp
  · -- the scales up to `min k i`
    have hterm : ∀ t : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * (t + N0 : ℕ))) * T (i - (t + N0 : ℕ)) ≤
        ENNReal.ofReal P * (q ^ t * (μ' (m0 + t + 1) +
          ∑ m ∈ Finset.range (m0 + t + 1), ENNReal.ofReal ((3 : ℝ) ^ (2 - (m : ℤ))) * μ' m)) := by
      intro t
      have hl : i - ((t + N0 : ℕ) : ℤ) = min k i - t := by lia
      have hlk : min k i - t ≤ k := by lia
      have hμ1 : μ (min k i - t + 1) = μ' (m0 + t + 1) := by
        rw [hμ']
        exact congrArg μ (by push_cast; lia)
      have hsum : ∑ u ∈ Finset.Ioc (min k i - t + 1) (k + 2),
            ENNReal.ofReal ((3 : ℝ) ^ (u - k)) * μ u =
          ∑ m ∈ Finset.range (m0 + t + 1), ENNReal.ofReal ((3 : ℝ) ^ (2 - (m : ℤ))) * μ' m := by
        refine Finset.sum_nbij' (fun u ↦ (k + 2 - u).toNat) (fun m : ℕ ↦ k + 2 - (m : ℤ))
          (fun u hu ↦ ?_) (fun m hm ↦ ?_) (fun u hu ↦ ?_) (fun m _ ↦ ?_) fun u hu ↦ ?_
        · rw [Finset.mem_Ioc] at hu
          rw [Finset.mem_range]
          lia
        · rw [Finset.mem_range] at hm
          rw [Finset.mem_Ioc]
          lia
        · rw [Finset.mem_Ioc] at hu
          lia
        · lia
        · rw [Finset.mem_Ioc] at hu
          have e : (((k + 2 - u).toNat : ℕ) : ℤ) = k + 2 - u := Int.toNat_of_nonneg (by lia)
          rw [hμ']
          dsimp only
          rw [e, sub_sub_cancel, show 2 - (k + 2 - u) = u - k by ring]
      rw [hl, hT1 _ hlk, hμ1, hsum, ← mul_assoc, ← mul_assoc]
      refine mul_le_mul' ?_ le_rfl
      rw [hq, ← ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_three _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _), ← ENNReal.ofReal_mul hP0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_intCast 3, ← Real.rpow_add three_pos, hPdef,
        ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have e : ((2 * (min k i - (t : ℤ) - k) : ℤ) : ℝ) = -2 * (m0 : ℝ) - 2 * t := by
        rw [hm0r]
        push_cast
        ring
      rw [e, Nat.cast_add]
      have h := mul_le_mul_of_nonneg_right hs4 (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
      linarith only [h]
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left, mul_comm C0, ENNReal.ofReal_mul hP0, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [hS, hq]
    exact hser μ' m0

end AnomalousScaling.TwoLevel
