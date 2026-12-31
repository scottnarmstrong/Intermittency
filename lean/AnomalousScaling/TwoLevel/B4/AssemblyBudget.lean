module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import AnomalousScaling.TwoLevel.B4.Tail

/-!
# Scalar budgets of the remainder

AZ proof of Theorem `t.two.level`(b), Step 4 (`sections/09-two-levels.tex:565-571`): the bounds
of the norms of `Y_{Q,k}` and `Y₂`, the profiles `(1 + t) 3^{-at} + √γ` of the cube errors and
their sums over the finite chains, and the number of pairs times the common norm bound.
-/

public section

namespace AnomalousScaling.TwoLevel

/-- The profile `(1 + t) 3^{-at} + √γ`, `t = j - c`, of a cube error. -/
@[expose] noncomputable def twoRemProfile (a γ : ℝ) (c j : ℤ) : ℝ :=
  (1 + ((j - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-a * ((j - c : ℤ) : ℝ)) + Real.sqrt γ

theorem twoRemProfile_nonneg {a γ : ℝ} {c j : ℤ} (h : c ≤ j) : 0 ≤ twoRemProfile a γ c j := by
  refine add_nonneg (mul_nonneg ?_ (Real.rpow_nonneg zero_le_three _)) (Real.sqrt_nonneg _)
  have : (0 : ℝ) ≤ ((j - c : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 h
  linarith only [this]

/-- Sums and the uniform bound of the profiles. -/
theorem exists_twoRem_profile_bounds {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ (γ : ℝ) (c j : ℤ), γ ≤ 1 → c < j → twoRemProfile a γ c j ≤ C + 1) ∧
      (∀ (γ : ℝ) (c L m : ℤ) (h Nstar : ℕ), c ≤ L - 5 → m - c ≤ (Nstar : ℤ) * h →
        ∑ j ∈ Finset.Ioc (L - 5) m, twoRemProfile a γ c j ≤
          C * ((1 + ((L - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-a * ((L - c : ℤ) : ℝ))) +
            (Nstar : ℝ) * h * Real.sqrt γ) ∧
      (∀ (γ : ℝ) (c m : ℤ) (h Nstar : ℕ), m - c ≤ (Nstar : ℤ) * h →
        ∑ j ∈ Finset.Ioc c m, twoRemProfile a γ c j ≤ C + (Nstar : ℝ) * h * Real.sqrt γ) := by
  obtain ⟨C, hC, H⟩ := exists_twoRem_profile_sum_le ha
  refine ⟨C, hC, fun γ c j hγ hcj ↦ ?_, fun γ c L m h Nstar hcL hm ↦ ?_,
    fun γ c m h Nstar hm ↦ ?_⟩
  · have hJ : j - c ∈ Finset.Ioc (max 0 (0 - 5 : ℤ)) (j - c) := by
      rw [Finset.mem_Ioc]
      omega
    have hsum := H 0 0 (j - c) 1 (j - c).toNat 0 le_rfl (by omega)
    simp only [Real.sqrt_zero, add_zero, mul_zero, sub_self, Int.cast_zero, Real.rpow_zero,
      mul_one] at hsum
    have hterm := (Finset.single_le_sum (f := fun i : ℤ ↦
      (1 + ((i - 0 : ℤ) : ℝ)) * (3 : ℝ) ^ (-a * ((i - 0 : ℤ) : ℝ))) (fun i hi ↦ by
        have hi0 : (0 : ℤ) ≤ i := by
          rw [Finset.mem_Ioc] at hi
          omega
        have : (0 : ℝ) ≤ ((i - 0 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ i - 0 by omega)
        exact mul_nonneg (by linarith only [this]) (Real.rpow_nonneg zero_le_three _)) hJ).trans
      hsum
    simp only [sub_zero] at hterm
    exact add_le_add hterm (Real.sqrt_le_one.2 hγ)
  · have h := H c L m h Nstar γ (by omega) hm
    dsimp only at h
    rwa [max_eq_right hcL] at h
  · have h := H c c m h Nstar γ le_rfl hm
    dsimp only at h
    rw [max_eq_left (show c - 5 ≤ c by omega)] at h
    simp only [twoRemProfile]
    simpa only [sub_self, Int.cast_zero, add_zero, mul_zero, Real.rpow_zero, mul_one] using h

/-- The norm bound of the factor `P_Q`. -/
theorem twoRem_budget_shell {Ae Pm A0 An AΨ AT q γ h ν Λ : ℝ} (hAe : 0 ≤ Ae) (hPm : 0 ≤ Pm)
    (hA0 : 0 ≤ A0) (hAn : 0 ≤ An) (hAΨ : 0 ≤ AΨ) (hAT : 0 ≤ AT) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hγq : γ ≤ q) (hh : 1 ≤ h) (hν : 1 ≤ ν) (hΛ : Λ ≤ 2 * ν) :
    AT * (Λ * ((Ae * q * Pm * (1 + Ae * q * Pm)) * (A0 + A0)) +
        (An * h ^ 2 * q + An * h ^ 2 * q + AΨ * h ^ 2 * q + γ * h ^ 2)) ≤
      AT * (4 * (Ae * Pm * (1 + Ae * Pm)) * A0 + (2 * An + AΨ + 1)) * ν * h ^ 2 * q := by
  have hν0 : 0 ≤ ν := zero_le_one.trans hν
  have hh2 : (1 : ℝ) ≤ h ^ 2 := one_le_pow₀ hh
  set Cee := Ae * Pm * (1 + Ae * Pm) with hCee
  have hCee0 : 0 ≤ Cee := mul_nonneg (mul_nonneg hAe hPm)
    (add_nonneg zero_le_one (mul_nonneg hAe hPm))
  have hbe0 : 0 ≤ Ae * q * Pm := mul_nonneg (mul_nonneg hAe hq) hPm
  have hbeA : Ae * q * Pm ≤ Ae * Pm :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hAe hq1) hPm
  have hprod : Ae * q * Pm * (1 + Ae * q * Pm) ≤ q * Cee := by
    have h1 : Ae * q * Pm * (1 + Ae * q * Pm) ≤ (Ae * q * Pm) * (1 + Ae * Pm) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hbeA) hbe0
    exact h1.trans_eq (by rw [hCee]; ring)
  have hfirst : Λ * ((Ae * q * Pm * (1 + Ae * q * Pm)) * (A0 + A0)) ≤
      (4 * Cee * A0) * (ν * h ^ 2 * q) := by
    have h1 : Λ * ((Ae * q * Pm * (1 + Ae * q * Pm)) * (A0 + A0)) ≤
        (2 * ν) * ((q * Cee) * (A0 + A0)) :=
      mul_le_mul hΛ (mul_le_mul_of_nonneg_right hprod (add_nonneg hA0 hA0))
        (mul_nonneg (mul_nonneg hbe0 (add_nonneg zero_le_one hbe0)) (add_nonneg hA0 hA0))
        (mul_nonneg zero_le_two hν0)
    have h0 : 0 ≤ (4 * Cee * A0) * (ν * q) := mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCee0) hA0) (mul_nonneg hν0 hq)
    have h2 := le_mul_of_one_le_right h0 hh2
    exact h1.trans ((by ring : (2 * ν) * ((q * Cee) * (A0 + A0)) =
      (4 * Cee * A0) * (ν * q)).trans_le (h2.trans_eq (by ring)))
  have hsecond : An * h ^ 2 * q + An * h ^ 2 * q + AΨ * h ^ 2 * q + γ * h ^ 2 ≤
      (2 * An + AΨ + 1) * (ν * h ^ 2 * q) := by
    have hγh : γ * h ^ 2 ≤ h ^ 2 * q := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hγq (sq_nonneg _)
    have h0 : 0 ≤ (2 * An + AΨ + 1) * (h ^ 2 * q) := mul_nonneg
      (by linarith only [hAn, hAΨ]) (mul_nonneg (sq_nonneg _) hq)
    have h1 := le_mul_of_one_le_right h0 hν
    have h2 : (2 * An + AΨ + 1) * (h ^ 2 * q) * ν =
        (2 * An + AΨ + 1) * (ν * h ^ 2 * q) := by ring
    linarith only [hγh, h1, h2]
  exact (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hAT).trans_eq (by ring)

/-- The norm bound of the term `E_Q` of a descending cube. -/
theorem twoRem_budget_descent {Ae Af AA Pm q π1 π2 : ℝ} (hAe : 0 ≤ Ae) (hAf : 0 ≤ Af)
    (hAA : 0 ≤ AA) (hPm : 0 ≤ Pm) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hπ1 : 0 ≤ π1) (hπ2 : 0 ≤ π2)
    (hπm : π2 ≤ Pm) :
    Ae * q * π1 * (Af * (AA * q + AA * q)) + Ae * q * π2 * (1 + Ae * q * π2) * (AA * q) ≤
      (2 * Ae * Af * AA + Ae * (1 + Ae * Pm) * AA) * (q * q) * (π1 + π2) := by
  have hAq : 0 ≤ AA * q := mul_nonneg hAA hq
  have hb2 : 0 ≤ Ae * q * π2 := mul_nonneg (mul_nonneg hAe hq) hπ2
  have hb2m : Ae * q * π2 ≤ Ae * Pm := mul_le_mul (mul_le_of_le_one_right hAe hq1) hπm hπ2 hAe
  have hsec : Ae * q * π2 * (1 + Ae * q * π2) * (AA * q) ≤
      Ae * q * π2 * (1 + Ae * Pm) * (AA * q) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb2m) hb2) hAq
  have hx : 0 ≤ (2 * Ae * Af * AA) * (q * q) * π2 := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hAe) hAf) hAA)
      (mul_nonneg hq hq)) hπ2
  have hz : 0 ≤ Ae * (1 + Ae * Pm) * AA * (q * q) * π1 := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hAe
      (add_nonneg zero_le_one (mul_nonneg hAe hPm))) hAA) (mul_nonneg hq hq)) hπ1
  have hid : (2 * Ae * Af * AA + Ae * (1 + Ae * Pm) * AA) * (q * q) * (π1 + π2) =
      Ae * q * π1 * (Af * (AA * q + AA * q)) +
        Ae * q * π2 * (1 + Ae * Pm) * (AA * q) +
        ((2 * Ae * Af * AA) * (q * q) * π2 + Ae * (1 + Ae * Pm) * AA * (q * q) * π1) := by
    ring
  linarith only [hid, hsec, hx, hz]

/-- The norm bound of `Y₂` (`09:569-570`): the sums are over the finite chains of scales. -/
theorem twoRem_budget_rest {KP CE1 CE3 AA S1 S2 a1 a2 q γ : ℝ} {c L' L m : ℤ} {h Nstar : ℕ}
    (hKP : 0 ≤ KP) (hCE1 : 0 ≤ CE1) (hCE3 : 0 ≤ CE3) (hAA : 0 ≤ AA) (hS1 : 0 ≤ S1) (hq : 0 ≤ q)
    (hsγ : Real.sqrt γ ≤ q) (hhsγ : (h : ℝ) * Real.sqrt γ ≤ 1) (hcL' : c ≤ L')
    (hcL5 : c ≤ L - 5) (hLm : L ≤ m)
    (hhi : ∑ j ∈ Finset.Ioc (L - 5) m, twoRemProfile a1 γ c j ≤
      S1 * ((1 + ((L - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-a1 * ((L - c : ℤ) : ℝ))) +
        (Nstar : ℝ) * h * Real.sqrt γ)
    (hall1 : ∑ j ∈ Finset.Ioc c m, twoRemProfile a1 γ c j ≤ S1 + (Nstar : ℝ) * h * Real.sqrt γ)
    (hall2 : ∑ j ∈ Finset.Ioc c m, twoRemProfile a2 γ c j ≤ S2 + (Nstar : ℝ) * h * Real.sqrt γ) :
    KP * (((∑ j ∈ Finset.Ioc (L - 5) m, CE1 * q * twoRemProfile a1 γ c j) +
          ∑ j ∈ Finset.Ioc (L - 5) L, CE1 * q * twoRemProfile a1 γ c j) +
        ∑ j ∈ Finset.Ioc L' (L - 5),
          CE3 * (q * q) * (twoRemProfile a1 γ c j + twoRemProfile a2 γ c j)) +
      Real.sqrt γ * (AA * q + AA * q) ≤
    KP * (2 * CE1 * (S1 + Nstar)) *
        (q * ((1 + ((L - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-(a1 * ((L - c : ℤ) : ℝ))) +
          h * Real.sqrt γ)) +
      (KP * (CE3 * (S1 + S2 + 2 * Nstar)) + 2 * AA) * (q * q) := by
  set prof := (1 + ((L - c : ℤ) : ℝ)) * (3 : ℝ) ^ (-(a1 * ((L - c : ℤ) : ℝ))) with hprofd
  have hN0 : (0 : ℝ) ≤ Nstar := Nat.cast_nonneg _
  have hprof0 : 0 ≤ prof := by
    have : (0 : ℝ) ≤ ((L - c : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ L - c by omega)
    exact mul_nonneg (by linarith only [this]) (Real.rpow_nonneg zero_le_three _)
  set hs' := (h : ℝ) * Real.sqrt γ with hhs'
  have hhs0 : 0 ≤ hs' := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hhi' : ∑ j ∈ Finset.Ioc (L - 5) m, twoRemProfile a1 γ c j ≤
      (S1 + Nstar) * (prof + hs') := by
    refine hhi.trans ?_
    rw [neg_mul, ← hprofd, mul_assoc (Nstar : ℝ), ← hhs']
    have h1 := mul_nonneg hS1 hhs0
    have h2 := mul_nonneg hN0 hprof0
    linarith only [h1, h2]
  have hJ1 : ∑ j ∈ Finset.Ioc (L - 5) m, CE1 * q * twoRemProfile a1 γ c j ≤
      CE1 * q * ((S1 + Nstar) * (prof + hs')) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hhi' (mul_nonneg hCE1 hq)
  have hJ2 : ∑ j ∈ Finset.Ioc (L - 5) L, CE1 * q * twoRemProfile a1 γ c j ≤
      CE1 * q * ((S1 + Nstar) * (prof + hs')) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hhi') (mul_nonneg hCE1 hq)
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hLm)
      fun j hj _ ↦ twoRemProfile_nonneg ?_
    rw [Finset.mem_Ioc] at hj
    omega
  have hJ3 : ∑ j ∈ Finset.Ioc L' (L - 5),
        CE3 * (q * q) * (twoRemProfile a1 γ c j + twoRemProfile a2 γ c j) ≤
      CE3 * (q * q) * (S1 + S2 + 2 * Nstar) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCE3 (mul_nonneg hq hq))
    have hsub : Finset.Ioc L' (L - 5) ⊆ Finset.Ioc c m :=
      Finset.Ioc_subset_Ioc hcL' (by omega)
    have hN : (Nstar : ℝ) * h * Real.sqrt γ ≤ Nstar := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right hN0 hhsγ
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (f := twoRemProfile a1 γ c) hsub
      fun j hj _ ↦ twoRemProfile_nonneg (Finset.mem_Ioc.1 hj).1.le).trans hall1
    have h2 := (Finset.sum_le_sum_of_subset_of_nonneg (f := twoRemProfile a2 γ c) hsub
      fun j hj _ ↦ twoRemProfile_nonneg (Finset.mem_Ioc.1 hj).1.le).trans hall2
    linarith only [h1, h2, hN]
  have hex : Real.sqrt γ * (AA * q + AA * q) ≤ 2 * AA * (q * q) := by
    have hAq : 0 ≤ AA * q := mul_nonneg hAA hq
    refine (mul_le_mul_of_nonneg_right hsγ (add_nonneg hAq hAq)).trans_eq ?_
    ring
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hJ1 hJ2) hJ3) hKP)
    hex).trans_eq ?_
  ring

/-- The number of pairs times the common norm bound (`09:568`). -/
theorem twoRem_budget_count {N C1 C q γ x : ℝ} {h Nstar : ℕ} (hC1 : 0 ≤ C1) (hh : 1 ≤ h)
    (hC5 : 5 ≤ C) (hC : 3 * (1 + (Nstar : ℝ)) ^ 2 * C1 ≤ C) (hq : 0 ≤ q) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hx : 0 ≤ 1 + x) (hN : N ≤ 3 * (1 + x) ^ 2) (hxh : 1 + x ≤ (1 + Nstar) * h) :
    N * (C1 * (h : ℝ) ^ 3 * γ ^ (-(1 / 128 : ℝ)) * q) ≤
      C * q * (h : ℝ) ^ C * γ ^ (-(1 / 64 : ℝ)) := by
  set ν := γ ^ (-(1 / 128 : ℝ)) with hν
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) ≤ h := zero_le_one.trans hh1
  have hν0 : 0 ≤ ν := Real.rpow_nonneg hγ.le _
  have hC0 : 0 ≤ C := by linarith only [hC5]
  have hbY0 : 0 ≤ C1 * (h : ℝ) ^ 3 * ν * q :=
    mul_nonneg (mul_nonneg (mul_nonneg hC1 (pow_nonneg hh0 _)) hν0) hq
  have h1 : N ≤ 3 * ((1 + Nstar) * h) ^ 2 :=
    hN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxh 2) (by norm_num))
  have h2 : N * (C1 * (h : ℝ) ^ 3 * ν * q) ≤
      3 * (1 + (Nstar : ℝ)) ^ 2 * C1 * (h : ℝ) ^ 5 * ν * q := by
    refine (mul_le_mul_of_nonneg_right h1 hbY0).trans_eq ?_
    ring
  have h5 : (h : ℝ) ^ 5 ≤ (h : ℝ) ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hh1 (by exact_mod_cast hC5)
  have hν64 : ν ≤ γ ^ (-(1 / 64 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num)
  have h3 : 3 * (1 + (Nstar : ℝ)) ^ 2 * C1 * (h : ℝ) ^ 5 * ν * q ≤
      C * (h : ℝ) ^ C * γ ^ (-(1 / 64 : ℝ)) * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hC h5 (pow_nonneg hh0 _) hC0) hν64
      hν0 (mul_nonneg hC0 (Real.rpow_nonneg hh0 _))) hq
  exact (h2.trans h3).trans_eq (by ring)

end AnomalousScaling.TwoLevel
