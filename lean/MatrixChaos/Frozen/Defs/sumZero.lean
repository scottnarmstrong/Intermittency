module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # `sumZero`

Source: *Matrix multiplicative chaos*, `sections/12-spectra.tex:47`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- `𝔞 := {z ∈ ℝ^d : Σ_i z_i = 0}` (`12-spectra.tex:47`). -/
def sumZero (d : ℕ) : Set (Fin d → ℝ) := {z | ∑ i, z i = 0}

end MatrixChaos
