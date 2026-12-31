module

public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.SquareRootEstimate
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! # Positive square roots of bounded operators on a real Hilbert space -/

public section

namespace SpontaneousStochasticity.Current

open ContinuousLinearMap Filter Finset Interfaces.Twoform
open scoped ENNReal Topology

private noncomputable def current_rootCoeff (n : ℕ) : ℝ :=
  Ring.choose (1 / 2 : ℝ) n * (-1) ^ n

private theorem current_rootCoeff_zero : current_rootCoeff 0 = 1 := by
  simp [current_rootCoeff]

private theorem current_rootCoeff_succ_nonpos (n : ℕ) : current_rootCoeff (n + 1) ≤ 0 := by
  have hrec (k : ℕ) :
      ((k : ℝ) + 1) * current_rootCoeff (k + 1) =
        ((k : ℝ) - 1 / 2) * current_rootCoeff k := by
    have hc := Ring.choose_add_smul_choose ((1 / 2 : ℝ) - k) 1 k
    rw [Nat.add_comm 1 k, Nat.choose_succ_self_right, Ring.choose_one_right,
      sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, Nat.cast_succ] at hc
    unfold current_rootCoeff
    rw [pow_succ, ← mul_assoc, hc]
    ring
  induction n with
  | zero =>
    have h := hrec 0
    rw [current_rootCoeff_zero] at h
    linarith
  | succ k hk =>
    apply nonpos_of_mul_nonpos_left _ (by positivity : 0 < (k + 1 : ℕ) + (1 : ℝ))
    rw [mul_comm, hrec (k + 1)]
    exact mul_nonpos_of_nonneg_of_nonpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) hk

private theorem current_rootCoeff_tail_sum_le (s : Finset ℕ) :
    ∑ n ∈ s, -current_rootCoeff (n + 1) ≤ 1 := by
  have hs (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
      ∑ n ∈ s, -current_rootCoeff (n + 1) * r ^ (n + 1) ≤ 1 := by
    have hb : -r ∈ Metric.eball (0 : ℝ) 1 := by
      change edist (-r) (0 : ℝ) < 1
      rw [edist_dist, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hr.1,
        ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr.2
    have h := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 / 2).hasSum_sub hb
    have hmain : HasSum (fun n => current_rootCoeff n * r ^ n) ((1 - r) ^ (1 / 2 : ℝ)) := by
      convert h using 1
      · ext n
        simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
          current_rootCoeff, sub_zero]
        rw [mul_assoc, ← mul_pow, neg_one_mul]
    have htail : HasSum (fun n => -(current_rootCoeff (n + 1) * r ^ (n + 1)))
        (-((1 - r) ^ (1 / 2 : ℝ) - 1)) := by
      apply HasSum.neg
      simpa only [Finset.sum_range_one, current_rootCoeff_zero, pow_zero, mul_one] using
        (hasSum_nat_add_iff' 1).2 hmain
    simp_rw [neg_mul]
    exact (htail.summable.sum_le_tsum s (fun n _ => by
      rw [← neg_mul]; exact mul_nonneg (neg_nonneg.mpr (current_rootCoeff_succ_nonpos n))
        (pow_nonneg hr.1.le _))).trans (by
          rw [htail.tsum_eq]
          linarith only [Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) (1 / 2 : ℝ)])
  have hl : Tendsto (fun r : ℝ => ∑ n ∈ s, -current_rootCoeff (n + 1) * r ^ (n + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ s, -current_rootCoeff (n + 1))) := by
    have hcont : Continuous (fun r : ℝ => ∑ n ∈ s, -current_rootCoeff (n + 1) * r ^ (n + 1)) :=
      by fun_prop
    have := hcont.continuousWithinAt (s := Set.Iio 1) (x := 1)
    exact (by simpa only [ContinuousWithinAt, one_pow, mul_one] using this)
  refine le_of_tendsto hl ?_
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [hpos, eventually_mem_nhdsWithin] with r hr hlt
  exact hs r ⟨hr, hlt⟩

private theorem current_rootCoeff_convolution (n : ℕ) :
    ∑ p ∈ antidiagonal n, current_rootCoeff p.1 * current_rootCoeff p.2 =
      Ring.choose (1 : ℝ) n * (-1) ^ n := by
  simp only [current_rootCoeff]
  have h := Ring.add_choose_eq (r := (1 / 2 : ℝ)) (s := (1 / 2 : ℝ)) n (Commute.refl _)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
  rw [h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← mem_antidiagonal.mp hp, pow_add]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem current_root_of_one_sub {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hnorm : ‖A‖ ≤ 1) :
    ∃ S : H →L[ℝ] H, isPositiveSquareRoot (1 - A) S := by
  let f (n : ℕ) := current_rootCoeff n • A ^ n
  have htail : Summable (fun n => -current_rootCoeff (n + 1)) :=
    summable_of_sum_le (fun n => neg_nonneg.mpr (current_rootCoeff_succ_nonpos n))
      current_rootCoeff_tail_sum_le
  have htailBound : ∑' n, -current_rootCoeff (n + 1) ≤ 1 :=
    htail.tsum_le_of_sum_le current_rootCoeff_tail_sum_le
  have hterm (n : ℕ) : ‖f (n + 1)‖ ≤ -current_rootCoeff (n + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (current_rootCoeff_succ_nonpos n)]
    exact mul_le_of_le_one_right (neg_nonneg.mpr (current_rootCoeff_succ_nonpos n))
      ((norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) hnorm))
  have hsTail : Summable fun n => ‖f (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm htail
  have hsNorm : Summable fun n => ‖f n‖ := (summable_nat_add_iff 1).mp hsTail
  let S := ∑' n, f n
  have hstar : IsSelfAdjoint S := by
    change star (∑' n, f n) = ∑' n, f n
    rw [tsum_star]
    congr with n
    simp only [f, star_smul, star_trivial, star_pow, hA.star_eq]
  have hpos : S.IsPositive := by
    have hdist : ‖S - 1‖ ≤ 1 := by
      have hf0 : f 0 = 1 := by simp only [f, current_rootCoeff_zero, pow_zero, one_smul]
      have hsum : ∑' n, f (n + 1) = S - 1 := by
        simpa only [Finset.sum_range_one, hf0] using
          ((hasSum_nat_add_iff' 1).2 hsNorm.of_norm.hasSum).tsum_eq
      rw [← hsum]
      exact (norm_tsum_le_tsum_norm hsTail).trans ((hsTail.tsum_le_tsum hterm htail).trans htailBound)
    refine ⟨hstar.isSymmetric, fun x => ?_⟩
    change 0 ≤ inner ℝ (S x) x
    have hle : |inner ℝ ((S - 1) x) x| ≤ ‖x‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      calc
        ‖inner ℝ ((S - 1) x) x‖ ≤ ‖(S - 1) x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ ^ 2 := by
          rw [sq]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact ((S - 1).le_opNorm x).trans (by
            simpa only [one_mul] using (mul_le_mul_of_nonneg_right hdist (norm_nonneg x)))
    rw [sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq] at hle
    linarith only [(abs_le.mp hle).1]
  refine ⟨S, hpos, ?_⟩
  change S * S = 1 - A
  change (∑' n, f n) * (∑' n, f n) = 1 - A
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsNorm hsNorm]
  have hcoef (n : ℕ) :
      ∑ p ∈ antidiagonal n, f p.1 * f p.2 =
        (Ring.choose (1 : ℝ) n * (-1) ^ n) • A ^ n := by
    rw [← current_rootCoeff_convolution, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← mem_antidiagonal.mp hp, pow_add]
    exact smul_mul_smul_comm _ _ _ _
  simp_rw [hcoef]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, sub_eq_add_neg]
  · intro n hn
    have hn' : 1 < n := by
      rw [Finset.mem_range, not_lt] at hn
      omega
    rw [← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hn', Nat.cast_zero,
      zero_mul, zero_smul]

omit [CompleteSpace H] in
private theorem current_normalized_sub_norm_le (B : H →L[ℝ] H) (hB : B.IsPositive)
    {c : ℝ} (hc : 0 ≤ c) (hcb : c * ‖B‖ ≤ 1) :
    ‖1 - c • B‖ ≤ 1 := by
  let A := (1 : H →L[ℝ] H) - c • B
  change ‖A‖ ≤ 1
  have hA : A.IsSymmetric :=
    (isPositive_one (𝕜 := ℝ) (E := H)).isSymmetric.sub (hB.smul_of_nonneg hc).isSymmetric
  rw [A.norm_eq_iSup_rayleighQuotient hA]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hb : inner ℝ (B x) x ≤ ‖B‖ * ‖x‖ ^ 2 := by
    calc
      inner ℝ (B x) x ≤ ‖inner ℝ (B x) x‖ := le_abs_self _
      _ ≤ ‖B x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ ‖B‖ * ‖x‖ ^ 2 := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _)
  have hlow : 0 ≤ c * inner ℝ (B x) x := mul_nonneg hc (hB.inner_nonneg_left x)
  have hhigh : c * inner ℝ (B x) x ≤ ‖x‖ ^ 2 := calc
    _ ≤ c * (‖B‖ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hb hc
    _ ≤ _ := by
      rw [← mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcb (sq_nonneg ‖x‖)
  rw [rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real, abs_div, abs_of_nonneg
    (sq_nonneg ‖x‖), div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  change |inner ℝ (x - c • B x) x| ≤ _
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, abs_of_nonneg (sub_nonneg.mpr hhigh)]
  exact sub_le_self _ hlow

/-- A nonnegative bounded operator on a real Hilbert space has a unique
nonnegative square root. The binomial series is absolutely convergent at
the endpoint of the operator unit ball. -/
theorem current_exists_unique_positiveSquareRoot (B : H →L[ℝ] H) (hB : B.IsPositive) :
    ∃! S, isPositiveSquareRoot B S := by
  let c := 1 + ‖B‖
  have hc : 0 < c := by positivity
  have hci : c⁻¹ * ‖B‖ ≤ 1 := by
    rw [inv_mul_eq_div, div_le_one hc]
    exact le_add_of_nonneg_left zero_le_one
  have hA : IsSelfAdjoint (1 - c⁻¹ • B) :=
    (isPositive_one (𝕜 := ℝ) (E := H)).isSelfAdjoint.sub
      (hB.smul_of_nonneg (inv_nonneg.mpr hc.le)).isSelfAdjoint
  obtain ⟨S, hS⟩ := current_root_of_one_sub hA
    (current_normalized_sub_norm_le B hB (inv_nonneg.mpr hc.le) hci)
  let root := Real.sqrt c • S
  have hroot : isPositiveSquareRoot B root := by
    refine ⟨hS.1.smul_of_nonneg (Real.sqrt_nonneg _), ?_⟩
    change root * root = B
    have hs : S * S = 1 - (1 - c⁻¹ • B) := hS.2
    rw [show root * root = (Real.sqrt c * Real.sqrt c) • (S * S) from
      smul_mul_smul_comm _ _ _ _, Real.mul_self_sqrt hc.le, hs, sub_sub_cancel,
      smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  refine ⟨root, hroot, fun T hT => ?_⟩
  have h := current_positive_sqrt_norm_sub_le hT hroot
  simpa only [sub_self, norm_zero, Real.sqrt_zero, norm_le_zero_iff, sub_eq_zero] using h

end SpontaneousStochasticity.Current
