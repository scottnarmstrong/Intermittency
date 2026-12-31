module

public import MatrixChaos.Frozen.Defs.upperBoxDim

/-! # `packingDim`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:472` and `sections/12-spectra.tex:14, 38`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [EMetricSpace X]

/-- The packing dimension, as the modified upper box dimension
`dim_P s = inf {sup_n upperBoxDim (s_n) : s ⊆ ⋃_n s_n}` (Tricot; Falconer, *Fractal Geometry*,
§3.3, Proposition 3.8).
It is `-∞` exactly for `s = ∅`. -/
noncomputable def packingDim (s : Set X) : EReal :=
  ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n), ⨆ n, upperBoxDim (t n)

end MatrixChaos
