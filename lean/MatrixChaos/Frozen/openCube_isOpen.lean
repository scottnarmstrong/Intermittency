module

import MatrixChaos.Provider.openCube_isOpen
public import MatrixChaos.Frozen.Defs.openCube

/-! # `openCube_isOpen`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:467` and `sections/12-spectra.tex:25, 128`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

theorem openCube_isOpen (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    IsOpen (openCube a r hr) :=
  by exact MatrixChaos.Provider.openCube_isOpen a r hr

end MatrixChaos
