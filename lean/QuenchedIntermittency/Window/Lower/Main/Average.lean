module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.MeanInequalities

/-! # Minkowski for the two finite averages in the window comparison -/

public section

namespace QuenchedIntermittency.Window

/-- A pointwise comparison of the roots of nonnegative moments passes to their
finite averages. It applies both to the cell averages and to the outer average
over localization points after inserting the indicators of their good events. -/
theorem qiwinlowB_average_rpow_le {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p)
    (Z A B : ι → ℝ) (hZ : ∀ i, 0 ≤ Z i) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (h : ∀ i, Z i ^ (1 / p) ≤ A i ^ (1 / p) + B i ^ (1 / p)) :
    ((∑ i, Z i) / Fintype.card ι) ^ (1 / p) ≤
      ((∑ i, A i) / Fintype.card ι) ^ (1 / p) + ((∑ i, B i) / Fintype.card ι) ^ (1 / p) := by
  let a i := A i ^ (1 / p)
  let b i := B i ^ (1 / p)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hr {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / p)) ^ p = x := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hle (i : ι) : Z i ≤ (a i + b i) ^ p :=
    (hr (hZ i)).symm.le.trans (Real.rpow_le_rpow (Real.rpow_nonneg (hZ i) _) (h i) hp0.le)
  have hm := Real.Lp_add_le_of_nonneg Finset.univ hp
    (fun i _ ↦ Real.rpow_nonneg (hA i) (1 / p)) (fun i _ ↦ Real.rpow_nonneg (hB i) (1 / p))
  simp_rw [hr (hA _), hr (hB _)] at hm
  have hs := Real.rpow_le_rpow (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hZ i)
    (Finset.sum_le_sum fun i _ ↦ hle i) (one_div_nonneg.2 hp0.le)
  have hdiv {x : ℝ} (hx : 0 ≤ x) :
      (x / (Fintype.card ι : ℝ)) ^ (1 / p) = x ^ (1 / p) * ((Fintype.card ι : ℝ)⁻¹) ^ (1 / p) := by
    rw [div_eq_mul_inv, Real.mul_rpow hx (inv_nonneg.2 (Nat.cast_nonneg _))]
  rw [hdiv (Finset.sum_nonneg fun i _ ↦ hZ i), hdiv (Finset.sum_nonneg fun i _ ↦ hA i),
    hdiv (Finset.sum_nonneg fun i _ ↦ hB i), ← add_mul]
  exact mul_le_mul_of_nonneg_right (hs.trans hm) (by positivity)

end QuenchedIntermittency.Window
