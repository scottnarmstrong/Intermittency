module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `inviscidAnnealedExponent`

Source: *Lagrangian intermittency*, sections/01-statements.tex:344, sections/01-statements.tex:301-304. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `ζ^ann_p(ξ)` (Proposition 3.16(c), `01-statements.tex:344`): at `ν = 0`, with the inviscid cell matrices
`𝔹^{(0,0)}_Q` of *The intermittent field* Theorem 3.1(b) for `m = 0`, the lower limit as `N → ∞` of
`−N⁻¹ log₃ E[I_{0,−N}(p;ξ)]`, where `I_{0,−N}(p;ξ) = ⨍_{Q ∈ 𝒞_{−N}(□_{−2})} (3^{−N} |𝔹^{(0,0)}_Q ξ|)^p` (`e.H.def` at
`m = 0`, `n = −N`). The liminf starts at the first valid depth `N = 2` and uses positive orders and unit slopes. -/
@[expose] def inviscidAnnealedExponent (M : ABKModel d) (_hd : 2 ≤ d) (p : ℝ) (_hp : 0 < p)
    (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1) : EReal :=
  haveI := neZero_of_model M
  Filter.liminf (fun k : ℕ ↦
    let N := k + 2
    (-ENNReal.log (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
        ((3 : ℝ) ^ (-(N : ℤ)) * Book.Ch02.vecNorm
          (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ)) ^ p)
        ∂M.P.toMeasure) *
      ((((N : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal))) atTop

end

end LagrangianIntermittency
