module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import LagrangianIntermittency.Frozen.Defs.incrementStructureFn

/-! # `incrementExponent`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:341`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter TopologicalSpace
open SpontaneousStochasticity
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `ζ_p(u;B,v) = liminf_{r → 0} log I_{B,v}(r,p;u) / log r` (`01-statements.tex:338-342`,
`e.H.inc`), `r ↓ 0`, in `EReal`, with `log 0 = −∞` (`01-statements.tex:73`): `ENNReal.log`. -/
@[expose] def incrementExponent (p : ℝ) (u : Vec d → ℝ) (B : Set (Vec d)) (v : Vec d) : EReal :=
  Filter.liminf (fun r : ℝ ↦ ENNReal.log (incrementStructureFn B v r p u) * ((Real.log r)⁻¹ : ℝ))
    (𝓝[>] 0)

end

end LagrangianIntermittency
