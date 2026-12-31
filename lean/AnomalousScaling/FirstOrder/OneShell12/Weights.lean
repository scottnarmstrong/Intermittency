module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Finset.Basic

/-! # Summability of the one-shell weights
The two weight formulas and their sum bound in AZ 13:268–271.
-/

public section

namespace AnomalousScaling.FirstOrder

/-- Weight of a shell in the first-difference estimate (AZ 13:269). -/
@[expose] noncomputable def oneShellWeight (γ : ℝ) (L m k : ℤ) : ℝ :=
  if k ≤ L then √(1 + ((L : ℝ) - k)) * (3 : ℝ) ^ (-((L : ℝ) - k) / 4)
  else (1 + ((k : ℝ) - L)) * (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - L)) +
    √(1 + ((m : ℝ) - k)) * (3 : ℝ) ^ (-((m : ℝ) - k) / 4)

theorem oneShellWeight_nonneg (γ : ℝ) {L m k : ℤ} (hm : k ≤ m) :
    0 ≤ oneShellWeight γ L m k := by
  unfold oneShellWeight
  split
  · positivity
  · rename_i h
    have hm' : (k : ℝ) ≤ m := by exact_mod_cast hm
    have : (L : ℝ) ≤ k := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
    positivity

private noncomputable def envelope (n : ℕ) : ℝ :=
  (1 + n) * ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n

private theorem envelope_nonneg (n : ℕ) : 0 ≤ envelope n := by
  unfold envelope
  positivity

private theorem envelope_summable : Summable envelope := by
  let r : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_three _
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hg := summable_geometric_of_lt_one hr0 hr
  have hp := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr)
  change Summable (fun n : ℕ ↦ (1 + (n : ℝ)) * r ^ n)
  simpa only [add_mul, one_mul, pow_one] using hg.add hp

private theorem rpow_envelope (n : ℕ) :
    (1 + (n : ℝ)) * (3 : ℝ) ^ (-(n : ℝ) / 4) = envelope n := by
  unfold envelope
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 2
  ring

private theorem sqrt_profile_le (n : ℕ) :
    √(1 + (n : ℝ)) * (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ envelope n := by
  rw [← rpow_envelope]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_three _)
  have hn : (1 : ℝ) ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
  exact (Real.sqrt_le_left (zero_le_one.trans hn)).2
    (le_self_pow₀ hn (by decide : 2 ≠ 0))

/-- The weights on all upper shells have a uniform sum, as in AZ 13:271. -/
theorem sum_oneShellWeight_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : ℝ}, γ ≤ 1 / 256 → ∀ L' L m : ℤ,
      ∑ k ∈ Finset.Ioc L' m, oneShellWeight γ L m k ≤ C := by
  classical
  let T := ∑' n, envelope n
  have hT : 0 ≤ T := tsum_nonneg envelope_nonneg
  have hsum (A : Finset ℤ) (f : ℤ → ℕ) (hinj : Set.InjOn f (↑A : Set ℤ)) :
      ∑ k ∈ A, envelope (f k) ≤ T := by
    rw [← Finset.sum_image (f := envelope) (g := f) (fun _ hx _ hy ↦ hinj hx hy)]
    exact Summable.sum_le_tsum _ (fun n _ ↦ envelope_nonneg n) envelope_summable
  refine ⟨3 * T, by positivity, fun {γ} hγ L' L m ↦ ?_⟩
  let A := (Finset.Ioc L' m).filter (· ≤ L)
  let B := (Finset.Ioc L' m).filter (fun k ↦ ¬ k ≤ L)
  have hA {k : ℤ} (hk : k ∈ A) : k ≤ L := (Finset.mem_filter.1 hk).2
  have hB {k : ℤ} (hk : k ∈ B) : L < k := lt_of_not_ge (Finset.mem_filter.1 hk).2
  have hBm {k : ℤ} (hk : k ∈ B) : k ≤ m :=
    (Finset.mem_Ioc.1 (Finset.mem_filter.1 hk).1).2
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Ioc L' m) (p := (· ≤ L))]
  change (∑ k ∈ A, _) + (∑ k ∈ B, _) ≤ _
  have ha : ∑ k ∈ A, oneShellWeight γ L m k ≤ T := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (hsum A (fun k ↦ (L - k).toNat) ?_)
    · have hcast : ((L - k).toNat : ℝ) = (L : ℝ) - k := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hA hk))
      simpa only [hcast, oneShellWeight, ite_eq_left (hA hk)] using sqrt_profile_le (L - k).toNat
    · intro a ha b hb hab
      change (L - a).toNat = (L - b).toNat at hab
      have ha' := Int.toNat_of_nonneg (sub_nonneg.mpr (hA ha))
      have hb' := Int.toNat_of_nonneg (sub_nonneg.mpr (hA hb))
      omega
  have hb : ∑ k ∈ B, oneShellWeight γ L m k ≤ T + T := by
    calc
      _ ≤ ∑ k ∈ B, (envelope (k - L).toNat + envelope (m - k).toNat) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkl : (0 : ℝ) ≤ (k : ℝ) - L := by
          exact_mod_cast sub_nonneg.mpr (hB hk).le
        have hcast : ((k - L).toNat : ℝ) = (k : ℝ) - L := by
          exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hB hk).le)
        have hcast' : ((m - k).toNat : ℝ) = (m : ℝ) - k := by
          exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hBm hk))
        rw [oneShellWeight, ite_eq_right (hB hk).not_ge]
        refine add_le_add ?_ (by simpa only [hcast'] using sqrt_profile_le (m - k).toNat)
        rw [← rpow_envelope, hcast]
        apply mul_le_mul_of_nonneg_left _ (by linarith only [hkl])
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hprod := mul_nonneg (show 0 ≤ 1 - γ - 1 / 4 by linarith only [hγ]) hkl
        linarith only [hprod]
      _ ≤ T + T := by
        rw [Finset.sum_add_distrib]
        refine add_le_add (hsum B _ ?_) (hsum B _ ?_)
        · intro a ha b hb hab
          change (a - L).toNat = (b - L).toNat at hab
          have ha' := Int.toNat_of_nonneg (sub_nonneg.mpr (hB ha).le)
          have hb' := Int.toNat_of_nonneg (sub_nonneg.mpr (hB hb).le)
          omega
        · intro a ha b hb hab
          change (m - a).toNat = (m - b).toNat at hab
          have ha' := Int.toNat_of_nonneg (sub_nonneg.mpr (hBm ha))
          have hb' := Int.toNat_of_nonneg (sub_nonneg.mpr (hBm hb))
          omega
  linarith only [ha, hb]

end AnomalousScaling.FirstOrder
