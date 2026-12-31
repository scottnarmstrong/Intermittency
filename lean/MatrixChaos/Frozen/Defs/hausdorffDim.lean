module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # `hausdorffDim`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:472` and `sections/12-spectra.tex:14, 38`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [EMetricSpace X]

/-- The Hausdorff dimension with the source convention `dim_H ∅ := -∞` (`01-statements.tex:472`): Mathlib's `dimH` on
a nonempty set. -/
noncomputable def hausdorffDim (s : Set X) : EReal :=
  if s = ∅ then ⊥ else (dimH s : EReal)

end MatrixChaos
