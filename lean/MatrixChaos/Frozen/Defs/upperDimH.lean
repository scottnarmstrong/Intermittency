module

public import MatrixChaos.Frozen.Defs.hausdorffDim

/-! # `upperDimH`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:472`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The upper Hausdorff dimension of a measure, `inf {dim_H G : G Borel, μ(Gᶜ) = 0}` (`01-statements.tex:472`). -/
noncomputable def upperDimH (μ : Measure X) [IsFiniteMeasure μ] (_hμ : μ ≠ 0) : EReal :=
  ⨅ (G : Set X) (_ : MeasurableSet G) (_ : μ Gᶜ = 0), hausdorffDim G

end MatrixChaos
