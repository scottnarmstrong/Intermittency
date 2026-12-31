module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.CountBC.Range
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scalar bounds for the chain expansion

The admissible range supplies the small factor in AZ 09:222, and the
fractional exponent is restricted as in Appendix A (Q2).
-/

public section

namespace AnomalousScaling.TwoLevel

/-- After shrinking the upper threshold for (gamma), the logarithmic
block length can be absorbed in the window bound from AZ 09:222. -/
theorem exists_parentChain_smallness {κ : ℝ} (hκ : 2 / 3 < κ) {Q A : ℝ} (hQ : 0 < Q) (hA : 0 < A) :
    ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {γ p c : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ → c ∈ Set.Ioc 0 1 →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
        4 ≤ h ∧
        (h : ℝ) ^ 4 * Real.sqrt (γ * (p + h)) ≤ 2 * γ ^ (1 / 5 : ℝ) ∧
        Q * p ≤ A / (γ * (h : ℝ) ^ 2) ∧ Real.sqrt γ * h ≤ 1 := by
  obtain ⟨γ₁, hγ₁, hγ₁', hsmall⟩ :=
    Range.exists_block_length_threshold hκ 4 (show 0 < (1 / 20 : ℝ) by norm_num) 5
      (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨γ₂, hγ₂, hγ₂', horders⟩ :=
    Range.exists_block_length_threshold hκ 4 (show 0 < (1 / 2 : ℝ) by norm_num) 2
      (lt_min zero_lt_one (div_pos hA hQ))
  refine ⟨min γ₁ γ₂, ⟨lt_min hγ₁ hγ₂, (min_le_left _ _).trans hγ₁'⟩, ?_⟩
  intro γ p c hr hc h hh
  have ⟨h4R, hsmall₁⟩ := hsmall γ hr.1 (hr.2.1.trans (min_le_left _ _)) h hh
  have horders₁ := (horders γ hr.1 (hr.2.1.trans (min_le_right _ _)) h hh).2
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hsmall₁
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at horders₁
  have h4 : 4 ≤ h := by exact_mod_cast h4R
  have hh1 : (1 : ℝ) ≤ h := by linarith
  have hh0 : 0 < (h : ℝ) := zero_lt_one.trans_le hh1
  have hγ1 : γ ≤ 1 := hr.2.1.trans ((min_le_right _ _).trans (hγ₂'.trans (by norm_num)))
  have hpγ := Root.count_gamma_mul_p_le hr hc.1.le hc.2 hh (by omega)
  have ha : Real.sqrt (γ * (p + h)) ≤ γ ^ (1 / 4 : ℝ) + Real.sqrt γ * Real.sqrt h := by
    rw [mul_add, mul_comm γ p]
    have hpa : 0 ≤ p * γ := mul_nonneg (zero_le_two.trans hr.2.2.1) hr.1.le
    have hga : 0 ≤ γ * (h : ℝ) := mul_nonneg hr.1.le hh0.le
    have hsadd : Real.sqrt (p * γ + γ * (h : ℝ)) ≤ Real.sqrt (p * γ) + Real.sqrt (γ * h) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith only [Real.sq_sqrt hpa, Real.sq_sqrt hga,
        mul_nonneg (Real.sqrt_nonneg (p * γ)) (Real.sqrt_nonneg (γ * h))]
    refine hsadd.trans (add_le_add ?_ ?_)
    · refine (Real.sqrt_le_sqrt hpγ).trans_eq ?_
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.1.le]
      norm_num
    · exact (Real.sqrt_mul hr.1.le _).le
  have hγ5 : 0 < γ ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hr.1 _
  have hγ4 : γ ^ (1 / 4 : ℝ) = γ ^ (1 / 5 : ℝ) * γ ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hr.1]
    norm_num
  have hsqrt : Real.sqrt γ ≤ γ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr.1 hγ1 (by norm_num)
  have h₄ : (h : ℝ) ^ 4 * γ ^ (1 / 4 : ℝ) ≤ γ ^ (1 / 5 : ℝ) := by
    rw [hγ4, mul_left_comm, mul_comm ((h : ℝ) ^ 4)]
    refine (mul_le_mul_of_nonneg_left ?_ hγ5.le).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh1 (by norm_num : (4 : ℕ) ≤ 5))
      (Real.rpow_nonneg hr.1.le _)).trans hsmall₁
  have h₅ : (h : ℝ) ^ 4 * (Real.sqrt γ * Real.sqrt h) ≤ γ ^ (1 / 5 : ℝ) := by
    have hhS : Real.sqrt (h : ℝ) ≤ h := Real.sqrt_le_self_iff.2 (Or.inr hh1)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hsqrt hhS (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hr.1.le _)) (by positivity)).trans ?_
    rw [hγ4, show (h : ℝ) ^ 4 * (γ ^ (1 / 5 : ℝ) * γ ^ (1 / 20 : ℝ) * h) =
      γ ^ (1 / 5 : ℝ) * (γ ^ (1 / 20 : ℝ) * (h : ℝ) ^ 5) by ring]
    exact (mul_le_mul_of_nonneg_left hsmall₁ hγ5.le).trans_eq (mul_one _)
  change γ ^ (1 / 2 : ℝ) * (h : ℝ) ^ 2 ≤ _ at horders₁
  rw [← Real.sqrt_eq_rpow] at horders₁
  have hOrd : Q * (p * γ * (h : ℝ) ^ 2) ≤ A :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpγ (by positivity)) hQ.le).trans
      ((mul_le_mul_of_nonneg_left (horders₁.trans (min_le_right _ _)) hQ.le).trans_eq
        (mul_div_cancel₀ _ hQ.ne'))
  have hSpan : Real.sqrt γ * h ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show (h : ℝ) ≤ (h : ℝ) ^ 2 by
      nlinarith only [hh1, sq_nonneg ((h : ℝ) - 1)]) (Real.sqrt_nonneg _)).trans
        (horders₁.trans (min_le_left _ _))
  refine ⟨h4, ?_, ?_, hSpan⟩
  · have hh' := mul_le_mul_of_nonneg_left ha (show 0 ≤ (h : ℝ) ^ 4 by positivity)
    refine hh'.trans ?_
    rw [mul_add, two_mul]
    exact add_le_add h₄ h₅
  · rw [le_div_iff₀ (mul_pos hr.1 (pow_pos hh0 2))]
    exact (show Q * p * (γ * (h : ℝ) ^ 2) = Q * (p * γ * (h : ℝ) ^ 2) by ring).le.trans hOrd

/-- The scale amplification in the fractional term of Step 1, with the
exponent (1/128) from Appendix A. -/
theorem parentChain_scale_amp {κ γ s : ℝ} {h Nstar : ℕ} (hκ1 : κ ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : (h : ℤ) = blockLength κ γ) (hs : 0 < s)
    (hN : 1 ≤ Nstar) (hsN : s ≤ (128 * (Nstar : ℝ))⁻¹) {i k : ℤ}
    (hspan : i - k ≤ (Nstar : ℤ) * h) :
    (3 : ℝ) ^ (s * max ((i : ℝ) - k) 0) ≤ 3 * γ ^ (-(1 / 128 : ℝ)) := by
  have hlog : Real.logb 3 γ ≤ 0 := Real.logb_nonpos (by norm_num) hγ.le hγ1
  have hlen : (h : ℝ) ≤ 1 - Real.logb 3 γ := by
    have h := (Range.block_length_bounds hh).2
    rw [abs_of_nonpos hlog] at h
    linarith only [h, mul_nonneg (sub_nonneg.2 hκ1) (neg_nonneg.2 hlog)]
  have hN0 : (0 : ℝ) < Nstar := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hspan' : max ((i : ℝ) - k) 0 ≤ (Nstar : ℝ) * h := by
    refine max_le ?_ (by positivity)
    exact_mod_cast hspan
  have hsf : s * (Nstar : ℝ) ≤ 1 / 128 := by
    refine (mul_le_mul_of_nonneg_right hsN hN0.le).trans_eq ?_
    field_simp
  have hpower : s * max ((i : ℝ) - k) 0 ≤ 1 - Real.logb 3 γ / 128 := by
    calc
      _ ≤ s * ((Nstar : ℝ) * h) := mul_le_mul_of_nonneg_left hspan' hs.le
      _ ≤ (1 / 128 : ℝ) * h := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsf (Nat.cast_nonneg _)
      _ ≤ _ := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpower).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one,
    show -(Real.logb 3 γ / 128) = Real.logb 3 γ * (-(1 / 128 : ℝ)) by ring,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_logb (by norm_num) (by norm_num) hγ]

/-- The gap weights of the error expansions have a summable geometric part
and an additive (\sqrt{\gamma}) part over (N_*h) scales. -/
theorem exists_parentChain_weight_sum {δ : ℝ} (hδ : 0 < δ) (Nstar : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {γ : ℝ} {h : ℕ}, Real.sqrt γ * h ≤ 1 →
      ∀ L m : ℤ, L ≤ m → m - L ≤ (Nstar : ℤ) * h →
        (∑ j ∈ Finset.Ioc L m, ((1 + ((j - L : ℤ) : ℝ)) *
          (3 : ℝ) ^ (-(δ * ((j - L : ℤ) : ℝ))) + Real.sqrt γ)) ≤ C := by
  let r := (3 : ℝ) ^ (-δ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ)
  let a (n : ℕ) := (1 + (n : ℝ)) * r ^ n
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hs : Summable a := by
    have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
    have h₁ := summable_geometric_of_lt_one hr0.le hr1
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (k := 1) hr
    simpa only [a, add_mul, one_mul, pow_one] using h₁.add h₂
  refine ⟨1 + (∑' n, a n) + (Nstar : ℝ),
    by
      have hn : 0 ≤ ∑' n, a n := tsum_nonneg ha
      linarith only [hn, Nat.cast_nonneg (α := ℝ) Nstar], ?_⟩
  intro γ h hg L m hLm hspan
  let J := Finset.Ioc L m
  let f (j : ℤ) := (j - L).toNat
  have hf (j : ℤ) (hj : j ∈ J) : (f j : ℤ) = j - L :=
    Int.toNat_of_nonneg (sub_nonneg.2 (Finset.mem_Ioc.1 hj).1.le)
  have hinj : Set.InjOn f (↑J : Set ℤ) := by
    intro j hj k hk he
    have hh := congrArg (fun n : ℕ ↦ (n : ℤ)) he
    rw [hf j hj, hf k hk] at hh
    omega
  have hgeom : (∑ j ∈ J, (1 + ((j - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(δ * ((j - L : ℤ) : ℝ)))) ≤
      ∑' n, a n := by
    refine le_trans ?_ (hs.sum_le_tsum (J.image f) (fun n _ ↦ ha n))
    rw [Finset.sum_image hinj]
    apply le_of_eq
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : (f j : ℝ) = ((j - L : ℤ) : ℝ) := by exact_mod_cast hf j hj
    rw [show -(δ * ((j - L : ℤ) : ℝ)) = -δ * (f j : ℝ) by rw [hj']; ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
    simp only [a, r, hj']
  have hJ : (J.card : ℝ) ≤ (Nstar : ℝ) * h := by
    rw [show J.card = (m - L).toNat from Int.card_Ioc L m]
    exact_mod_cast (show ((m - L).toNat : ℤ) ≤ (Nstar : ℤ) * h by
      rwa [Int.toNat_of_nonneg (sub_nonneg.2 hLm)])
  have hrest : (J.card : ℝ) * Real.sqrt γ ≤ Nstar := by
    refine (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (h : ℝ)]
    exact (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans_eq (mul_one _)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith only [hgeom, hrest]

end AnomalousScaling.TwoLevel
