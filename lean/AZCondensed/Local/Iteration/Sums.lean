module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Finite sums in the concentric-cube iteration. -/

public section

open scoped BigOperators

namespace AZCondensed.Local.Iteration

/-- The backward Volterra recurrence is bounded by the exponential of its
nonnegative coefficients. -/
theorem le_exp_sum_of_backward_recurrence (a u : ℤ → ℝ) (A : ℝ) (hA : 0 ≤ A) (b : ℤ)
    (ha : ∀ j ≤ b, 0 ≤ a j)
    (hrec : ∀ i ≤ b, u i ≤ A + ∑ j ∈ Finset.Ioc i b, a j * u j)
    (i : ℤ) (hi : i ≤ b) :
    u i ≤ A * Real.exp (∑ j ∈ Finset.Ioc i b, a j) := by
  let F := fun i ↦ A + ∑ j ∈ Finset.Ioc i b, a j * u j
  refine (hrec i hi).trans ?_
  change F i ≤ _
  induction i, hi using Int.leInductionDown with
  | base => simp [F]
  | pred n hn ih =>
    have hset : Finset.Ioc (n - 1) b = insert n (Finset.Ioc n b) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnmem : n ∉ Finset.Ioc n b := by simp
    have hstep : F (n - 1) = F n + a n * u n := by
      simp only [F, hset, Finset.sum_insert hnmem]
      ring
    rw [hstep, hset, Finset.sum_insert hnmem, Real.exp_add]
    calc
      _ ≤ F n + a n * F n := add_le_add_right (mul_le_mul_of_nonneg_left (hrec n hn) (ha n hn)) _
      _ = (1 + a n) * F n := by ring
      _ ≤ (1 + a n) * (A * Real.exp (∑ j ∈ Finset.Ioc n b, a j)) :=
        mul_le_mul_of_nonneg_left ih (by linarith only [ha n hn])
      _ ≤ Real.exp (a n) * (A * Real.exp (∑ j ∈ Finset.Ioc n b, a j)) :=
        mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp (a n)) (by positivity)
      _ = _ := by ring

private theorem sum_geometric_gap (f : ℤ → ℤ) (S : Finset ℤ)
    (hf : ∀ j ∈ S, 0 ≤ f j) (hinj : Set.InjOn f S) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∑ j ∈ S, q ^ (f j).toNat ≤ (1 - q)⁻¹ := by
  classical
  have hi : Set.InjOn (fun j ↦ (f j).toNat) S := by
    intro x hx y hy hxy
    apply hinj hx hy
    change (f x).toNat = (f y).toNat at hxy
    have hx' := hf x hx
    have hy' := hf y hy
    omega
  rw [← Finset.sum_image hi]
  exact (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
    (summable_geometric_of_lt_one hq hq')).trans_eq (tsum_geometric_of_lt_one hq hq')

/-- The unweighted geometric forcing sum is bounded independently of the
number of concentric scales. -/
theorem iteration_geometric_sum (i b : ℤ) :
    ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-((b : ℝ) - j) / 4) ≤
      (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
  have hq : 0 ≤ (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hq' : (3 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).le.trans
    (sum_geometric_gap (fun j ↦ b - j) (Finset.Ioc i b) ?_ ?_ hq hq')
  · have hj' := (Finset.mem_Ioc.1 hj).2
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    have hcast : (((b - j).toNat : ℕ) : ℝ) = (b : ℝ) - j := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hj')
    rw [hcast]
    ring
  · intro j hj
    exact sub_nonneg.mpr (Finset.mem_Ioc.1 hj).2
  · intro j _ k _ h
    change b - j = b - k at h
    omega

/-- The geometric forcing sum with the affine-excess weights retains the
quarter-power decay from the outer scale. -/
theorem iteration_weighted_geometric_sum (i b : ℤ) :
    ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * (3 : ℝ) ^ (-((b : ℝ) - j) / 4) ≤
      (1 - (3 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) := by
  have hq : 0 ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
  have hq' : (3 : ℝ) ^ (-(3 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  rw [Finset.sum_congr rfl (fun j hj ↦ show _ =
      ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - i).toNat * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) by
    rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    have hcast : (((j - i).toNat : ℕ) : ℝ) = (j : ℝ) - i := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_Ioc.1 hj).1.le)
    rw [hcast]
    push_cast
    ring), ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (sum_geometric_gap (fun j ↦ j - i) (Finset.Ioc i b)
      (fun j hj ↦ sub_nonneg.mpr (Finset.mem_Ioc.1 hj).1.le) (by intro j _ k _ h; change j - i = k - i at h; omega) hq hq')
    (by positivity)

end AZCondensed.Local.Iteration
