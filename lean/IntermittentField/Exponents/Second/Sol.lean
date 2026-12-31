module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Pullback.Solution
public import AnomalousScaling.Weighted.Basic.Affine
public import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# The solution `u^ν_0[ξ]` as an `H¹` function (§8.3)

For a coefficient field `a` on `□_0` and `ξ`, `solutionFun`/`solutionGrad` are realized by an `H¹(□_0)` weak solution.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace IntermittentField

variable {d : ℕ} [NeZero d]

theorem extwo_solution (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a) (ξ : Vec d) :
    ∃ u : H1Function (cube (0 : Vec d) 0), IsDivFormWeakSolutionOn a (cube 0 0) u 0 ∧
      u.toFun =ᵐ[volume.restrict (cube 0 0)] TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) a ha ξ 0 ∧
      u.grad =ᵐ[volume.restrict (cube 0 0)] solutionGrad (cube 0 0) (cube_isDomain 0 0) a ha ξ 0 := by
  have hconv : IsOpenBoundedConvexDomain (cube (0 : Vec d) 0) := by
    have := isOpenBoundedConvexDomain_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (0 : Vec d) 0
    rwa [compare_rotCube_one] at this
  obtain ⟨u, -, hfun, hgr, hu⟩ := Weighted.exists_h1_of_isWeakSolution hconv
    ((eq_solution_iff (cube (0 : Vec d) 0) (cube_isDomain 0 0) a ha ξ 0 _).1 rfl)
  exact ⟨u, fun φ ↦ (hu φ).trans (congrArg Neg.neg (integral_congr_ae (by
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) 0))] with x hx
    rw [hx]))), hfun, hgr⟩

end IntermittentField
