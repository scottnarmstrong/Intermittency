module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain

/-! # `IsInviscidLimit`

Source: *The intermittent field*, `sections/01-statements.tex:172-177`. -/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `u` is the inviscid limit `u⁰_m[ξ]` at the realization `ω` (Theorem 3.1(a), `01-statements.tex:177`): `u⁰`
is continuous on `□̄_m`, equals `ℓ_ξ` on `∂□_m`, and `u^ν_m[ξ] → u⁰` uniformly on `□̄_m` as `ν ↓ 0`. On the
carrier `Vec d → ℝ` the function is extended by `ℓ_ξ` outside `□_m` (then "continuous on `ℝ^d`" is "continuous
on `□̄_m` with boundary values `ℓ_ξ`"). `u^ν_m[ξ]` is AZ's `TwoLevel.solutionFun` (an a.e. representative), so
the uniform distance is the essential sup on `□_m`. -/
@[expose] def IsInviscidLimit [NeZero d] (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d)
    (u : Vec d → ℝ) : Prop :=
  Continuous u ∧ (∀ x, x ∉ cube 0 m → u x = vecDot ξ x) ∧
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      eLpNorm (fun x ↦ TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField ν.1 m ω)
        (coeffField_isUniformlyElliptic ν.2 m ω (cube_isDomain 0 m).2.1) ξ 0 x - u x) ⊤
        (volume.restrict (cube 0 m)))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0)

end

end IntermittentField
