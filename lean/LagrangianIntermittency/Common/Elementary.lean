module

public import AnomalousScaling.Model.Core.Facts
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two elementary identities shared by several Lagrangian files

`3^{-n}` to a real power, and the coordinate dot product `vecDot` as the Euclidean inner product.
-/

public section

namespace LagrangianIntermittency.Common

open Homogenization

theorem three_zpow_neg_rpow (n : ℤ) (t : ℝ) :
    ((3 : ℝ) ^ (-n)) ^ t = (3 : ℝ) ^ (-(n : ℝ) * t) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  push_cast
  rfl

theorem vecDot_eq_inner {d : ℕ} (w z : Vec d) :
    vecDot w z = inner ℝ (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z) := by
  simp [vecDot, PiLp.inner_apply, mul_comm]

end LagrangianIntermittency.Common
