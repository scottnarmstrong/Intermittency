module

public import AnomalousScaling.Prelim.Defs.Weighted
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric discounts in weighted perturbation estimates
-/

public section

namespace AnomalousScaling

/-- The nonnegative weights below the root have sum one. -/
theorem perturb_hasSum_discount {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * (n : ℝ))) 1 := by
  let p := (3 : ℝ) ^ (-(2 * s))
  have hp₀ : 0 ≤ p := Real.rpow_nonneg three_pos.le _
  have hp : p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he : (1 - p) * (1 - p)⁻¹ = 1 := mul_inv_cancel₀ (sub_pos.2 hp).ne'
  have h := ((hasSum_geometric_of_lt_one hp₀ hp).mul_left (1 - p)).congr_fun (fun n ↦
    show (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) = _ by
      rw [Real.rpow_mul_natCast three_pos.le])
  simpa only [he] using h

/-- The weights on all occupied scales of a family have mass at most two
when the top scale is at most two steps above the reference scale. -/
theorem perturb_discount_mass {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 32) (l : ℤ)
    (w : ℤ → ℝ)
    (hw : ∀ k ≤ l + 2, w k =
      (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((l - k : ℤ) : ℝ))) :
    let w' := fun k ↦ if k ≤ l + 2 then w k else 0
    Summable w' ∧ (∑' k, w' k) ≤ 2 := by
  intro w'
  let p : ℕ → ℤ := fun n ↦ l + 2 - (n : ℤ)
  have hp : Function.Injective p := fun n m h ↦ by dsimp [p] at h; omega
  have hsupp : ∀ k ∉ Set.range p, w' k = 0 := by
    intro k hk
    have hl : ¬ k ≤ l + 2 := by
      intro hl
      exact hk ⟨(l + 2 - k).toNat, by
        dsimp [p]
        rw [Int.toNat_of_nonneg (sub_nonneg.2 hl)]
        omega⟩
    exact ite_eq_right hl
  have hsum : HasSum w' ((3 : ℝ) ^ (4 * s)) := by
    refine (hp.hasSum_iff hsupp).1 ?_
    have h := (perturb_hasSum_discount hs).mul_left ((3 : ℝ) ^ (4 * s))
    rw [mul_one] at h
    refine h.congr_fun fun n ↦ ?_
    have hn : p n ≤ l + 2 := by dsimp [p]; omega
    change (if p n ≤ l + 2 then w (p n) else 0) = _
    rw [ite_eq_left hn, hw _ hn, mul_left_comm, ← Real.rpow_add three_pos]
    congr 2
    dsimp [p]
    push_cast
    ring
  refine ⟨hsum.summable, hsum.tsum_eq.le.trans ?_⟩
  have h : (3 : ℝ) ^ (4 * s) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact h.trans (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num)

/-- A linear lower bound for the normalization of a geometric discount. -/
theorem perturb_discount_ge {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    (4 / 3 : ℝ) * s ≤ 1 - (3 : ℝ) ^ (-(2 * s)) := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.2 (show 2 * s ≤ 1 by linarith)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs)
    zero_le_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (sub_add_cancel 1 (2 * s))
  rw [Real.one_rpow, one_mul, Real.inv_rpow three_pos.le, ← Real.rpow_neg three_pos.le] at h
  linarith

end AnomalousScaling
