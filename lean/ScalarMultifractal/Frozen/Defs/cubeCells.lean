module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Pullback.Measurable

/-! # `cubeCells`

Source: *The multifractal structure*, `sections/01-setting.tex:24-28`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- The cells `𝒞_n(V)` of scale `n ≤ k` of the lattice cube `V = 3^k z + □_k` (Quenched Definition
2.2(a)): the cubes `3^k z + 3^n y + □_n` with `3^n y ∈ □_k` (AZ's `cellIndex`). Since `3^{k−n}` is an
odd integer, these are exactly the lattice cubes of scale `n` contained in `V`. A finite family
(AZ's `finite_cellIndex`), the argument of `MatrixChaos.partitionExponent`. -/
@[expose] def cubeCells (z : Fin d → ℤ) (k n : ℤ) (_h : n ≤ k) : Finset (Set (Vec d)) :=
  (AnomalousScaling.finite_cellIndex d n k).toFinset.image
    fun y ↦ cube (latticePt k z + latticePt n y) n

end

end ScalarMultifractal
