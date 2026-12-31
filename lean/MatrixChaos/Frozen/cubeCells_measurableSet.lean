module

import MatrixChaos.Provider.cubeCells_measurableSet
public import MatrixChaos.Frozen.Defs.cubeCells
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # `cubeCells_measurableSet`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:467` and `sections/12-spectra.tex:25, 128`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

theorem cubeCells_measurableSet (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (N : ℕ) :
    ∀ Q ∈ cubeCells a r hr N, MeasurableSet Q :=
  by exact MatrixChaos.Provider.cubeCells_measurableSet a r hr N

end MatrixChaos
