module

public import AnomalousScaling.Frozen.Defs.solutionZeroTrace
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-! # The viscosity profile `t ↦ u^t - ℓ_e` and its derivative (07:71–73)

On the unit cube `D = □_0`, `ivderiv_w e ω t` is the zero-trace part `u^t - ℓ_e ∈ H¹₀(D)` of the
solution with affine datum `ℓ_e` and field `t I + k_0(ω)`, and `ivderiv_dot e ω t` is its derivative
`u̇^t` in `t`. The profile is extended by `0` to `t ≤ 0`, where the problem is not elliptic. -/

public section

open AnomalousScaling Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions

namespace IntermittentField

variable {d : ℕ}

/-- `t ↦ u^t_0[e] - ℓ_e ∈ H¹₀(D)` (07:71), with value `0` for `t ≤ 0`. -/
@[expose] noncomputable def ivderiv_w [NeZero d] (e : Vec d) (ω : ℤ → ShellField d) (t : ℝ) :
    ZeroTraceSobolev (cube (0 : Vec d) 0) :=
  if h : 0 < t then
    solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) (coeffField t 0 ω)
      (coeffField_isUniformlyElliptic h 0 ω (cube_isDomain 0 0).2.1) e 0
  else 0

/-- The derivative `u̇^t` in the viscosity, as the derivative of `ivderiv_w`. -/
@[expose] noncomputable def ivderiv_dot [NeZero d] (e : Vec d) (ω : ℤ → ShellField d) (t : ℝ) :
    ZeroTraceSobolev (cube (0 : Vec d) 0) :=
  deriv (ivderiv_w e ω) t

/-- For positive viscosity `ivderiv_w` is AZ's zero-trace solution `solutionZeroTrace`. -/
theorem ivderiv_w_eq [NeZero d] (e : Vec d) (ω : ℤ → ShellField d) (ν : {v : ℝ // 0 < v}) :
    ivderiv_w e ω ν.1 =
      solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
        (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) e 0 :=
  by simp [ivderiv_w, ν.2]

end IntermittentField
