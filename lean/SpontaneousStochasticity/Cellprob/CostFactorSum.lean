module

public import SpontaneousStochasticity.Cellprob.Factors
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The cell-counted geometric sum for cost moments -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization
open scoped ENNReal

/-- At depth `n` there are `3^(d n)` cells. The cost-moment weights
are summable when the exponent surplus `eta * p` exceeds (d). -/
theorem cellCost_weightedDepth_tsum_lt_top {d : ℕ} (Q : Homogenization.TriadicCube d)
    {q : ℝ} (hq : (d : ℝ) < q) :
    (∑' n : ℕ, ENNReal.ofReal
      ((3 : ℝ) ^ (d * n : ℕ) * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ q)) < ⊤ := by
  let R := cubeScaleFactor Q
  have hR : 0 < R := by dsimp [R, cubeScaleFactor]; positivity
  let a := (3 : ℝ) ^ ((d : ℝ) - q)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have ha : a < 1 := by
    change (3 : ℝ) ^ ((d : ℝ) - q) < 1
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (sub_neg.mpr hq)
  have he (n : ℕ) :
      (3 : ℝ) ^ (d * n : ℕ) * (R / (3 : ℝ) ^ n) ^ q = R ^ q * a ^ n := by
    rw [Real.div_rpow hR.le (by positivity), div_eq_mul_inv, ← Real.rpow_natCast (3 : ℝ) (d * n),
      ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    rw [mul_left_comm, ← Real.rpow_add (by norm_num)]
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2
    push_cast
    ring
  have hsum : Summable (fun n : ℕ =>
      (3 : ℝ) ^ (d * n : ℕ) * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ q) :=
    ((hasSum_geometric_of_lt_one ha0 ha).summable.mul_left (R ^ q)).congr (fun n => (he n).symm)
  exact lt_top_iff_ne_top.mpr hsum.tsum_ofReal_ne_top

end SpontaneousStochasticity.Cellprob
