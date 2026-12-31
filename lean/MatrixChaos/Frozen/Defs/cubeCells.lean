module

public import MatrixChaos.Frozen.Defs.gridCube

/-! # `cubeCells`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:467` and `sections/12-spectra.tex:25, 128`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

open Classical in
/-- The cells of integer scale `N` of the cube `openCube a r`: the `3^{dN}` closed cubes of side
`3^{-N} r` subdividing its closure (`01-statements.tex:467`). -/
noncomputable def cubeCells (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (N : ℕ) :
    Finset (Set (EuclideanSpace ℝ (Fin d))) :=
  Finset.univ.image fun k : Fin d → Fin (3 ^ N) =>
    gridCube a (r / 3 ^ N) (by positivity) fun i => (k i : ℤ)

end MatrixChaos
