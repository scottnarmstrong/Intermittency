module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import QuenchedIntermittency.Frozen.Defs.roughestCell

/-! # `roughestExponent`

Source: *Quenched intermittency*, `sections/01-statements.tex:305-308`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `s(ξ) = liminf_N (−N⁻¹ log₃ g_N(ξ))` ((e.l.s), `01-statements.tex:308`), with `N = k + 2` and
`log 0 = −∞`. Theorem 3.15(a) establishes `0 ≤ s(ξ)` on its almost-sure domain. -/
@[expose] def roughestExponent [NeZero d] (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (ω : ℤ → ShellField d) : EReal :=
  liminf (fun k : ℕ ↦ -(ENNReal.log (ENNReal.ofReal (roughestCell ((k : ℤ) + 2) (by omega) ξ hξ ω)) *
    ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ))) atTop

end

end QuenchedIntermittency
