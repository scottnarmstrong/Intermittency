module

public import QuenchedIntermittency.Lower.Bad.Region
public import QuenchedIntermittency.Lower.Cells.Scales
public import IntermittentField.Frozen.Defs.cellOf
import Mathlib.Basic.ENNReal.Inv

/-! # Bad events along the paths of base cells

The cell index at each scale is obtained by rounding the base centre,
as in Step 3 of Theorem 3.1 (`05-lower.tex:26–28`).
-/

@[expose] public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open scoped Classical ENNReal

namespace QuenchedIntermittency

/-- The event that the scale-`L` cell of index `z` has fewer than `T/10`
good ancestors at scales `L + Δ, …, L + TΔ`. -/
def lowBadCellEvent {Ω : Type*} {d : ℕ} (L : ℤ) (Δ T : ℕ)
    (good : ℤ → (Fin d → ℤ) → Set Ω) (z : Fin d → ℤ) : Set Ω :=
  {ω | 10 * (Finset.univ.filter fun t : Fin T ↦
    let l := lowScale L 0 Δ (t.val + 1)
    ω ∈ good l (cellOf l (latticePt L z))).card < T}



end QuenchedIntermittency
