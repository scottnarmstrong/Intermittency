module

import MatrixChaos.Provider.cubeCells_nonempty
public import MatrixChaos.Frozen.Defs.cubeCells

/-! # `cubeCells_nonempty`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:467` and `sections/12-spectra.tex:25, 128`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

theorem cubeCells_nonempty (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (N : ℕ) :
    (cubeCells a r hr N).Nonempty :=
  by exact MatrixChaos.Provider.cubeCells_nonempty a r hr N

end MatrixChaos
