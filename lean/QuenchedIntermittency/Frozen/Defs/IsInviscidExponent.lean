module

public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # `IsInviscidExponent`

Source: *Quenched intermittency*, `sections/01-statements.tex:87-91`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `x = ξ_p` (e.inviscid.xi, `01-statements.tex:89`): for every unit vector `e′`, `N⁻¹ log₃ 𝒮⁰_p(N) → x` as `N → ∞`
(in `EReal`, `log 0 = −∞`; `N = k + 2`). The property says "does not depend on `e′`" (`01-statements.tex:91`) by
quantifying over every `e′`. -/
@[expose] def IsInviscidExponent (M : ABKModel d) (p x : ℝ) : Prop :=
  ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    Tendsto (fun k : ℕ ↦ ENNReal.log (inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (x : EReal))

end

end QuenchedIntermittency
