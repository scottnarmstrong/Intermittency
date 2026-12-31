module

public import MatrixChaos.Frozen.Defs.closedCube

/-! # `gridCube`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:467` and `sections/12-spectra.tex:25, 128`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The closed cube `a + r (k + [0, 1]^d)` of the grid of side `r` and offset `a`. -/
def gridCube (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (k : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  closedCube (a + WithLp.toLp 2 (fun i => r * k i)) r hr

end MatrixChaos
