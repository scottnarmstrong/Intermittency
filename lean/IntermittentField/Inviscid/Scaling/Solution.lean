module

public import IntermittentField.Inviscid.Scaling.Coefficient
public import AnomalousScaling.Fresh.Inner.Dilation
import IntermittentField.Inviscid.Scaling.Average
import AnomalousScaling.Prelim.Pullback.Solution

/-! Exact scaling of the positive-viscosity solution, (e.inv.scaling) of §7.1. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Fresh
open Homogenization MeasureTheory SpontaneousStochasticity
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The solution at scale `m + k` and viscosity `ν`, rescaled by `3 ^ (-k)`, is the solution at
scale `m` and viscosity `3 ^ (-γ k) ν` in the dilated sample: (e.inv.scaling), almost everywhere
in `□_m`. -/
theorem ivscale_solution (M : ABKModel d) (hγ : 0 < M.gamma)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) (m k : ℤ)
    (ν : {v : ℝ // 0 < v}) (ξ : Vec d) :
    ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) m),
      TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m)
          (coeffField (ivscale_viscosity M.gamma k ν).1 m (Shell.dilate M.gamma k ω))
          (coeffField_isUniformlyElliptic (ivscale_viscosity M.gamma k ν).2 m _
            (cube_isDomain 0 m).2.1) ξ 0 y =
        (3 : ℝ) ^ (-k) *
          TwoLevel.solutionFun (cube 0 (m + k)) (cube_isDomain 0 (m + k))
            (coeffField ν.1 (m + k) ω)
            (coeffField_isUniformlyElliptic ν.2 (m + k) ω (cube_isDomain 0 (m + k)).2.1) ξ 0
            ((3 : ℝ) ^ k • y) := by
  have hr : 0 < (3 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h := solutionFun_dilation_ae hr (zero_cube_dilation (d := d) m k)
    (isOpenBoundedConvexDomain_cube_zero m) (isOpenBoundedConvexDomain_cube_zero (m + k))
    (cube_isDomain 0 m) (cube_isDomain 0 (m + k))
    (coeffField_isUniformlyElliptic ν.2 (m + k) ω (cube_isDomain 0 (m + k)).2.1)
    (coeffField_isUniformlyElliptic (ivscale_viscosity M.gamma k ν).2 m _ (cube_isDomain 0 m).2.1)
    (fun y ↦ ivscale_coeffField M hγ hω m k ν y) ξ
  simpa only [zpow_neg] using h


end IntermittentField
