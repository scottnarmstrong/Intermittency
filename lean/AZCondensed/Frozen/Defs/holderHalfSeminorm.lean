module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # `holderHalfSeminorm` (Section 3.5)

The supremum is over pairs of distinct points.
-/

@[expose] public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The Hölder-1/2 seminorm of the almost-everywhere class of `g` on an open cube `U`.
The value is infinite if no Hölder representative exists. Both norms in the
quotient are Euclidean. -/
def holderHalfSeminorm (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ⨅ (g' : Vec d → Vec d) (_ : g' =ᵐ[volume.restrict U] g),
    ⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y,
      ENNReal.ofReal (Book.Ch02.vecNorm (g' x - g' y) /
        Book.Ch02.vecNorm (x - y) ^ (1 / 2 : ℝ))

end

end AZCondensed
