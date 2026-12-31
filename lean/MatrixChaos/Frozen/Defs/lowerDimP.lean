module

public import MatrixChaos.Frozen.Defs.packingDim

/-! # `lowerDimP`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:472`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The lower packing dimension of a measure, `inf {dim_P G : G Borel, μ(G) > 0}` (`01-statements.tex:472`). -/
noncomputable def lowerDimP (μ : Measure X) [IsFiniteMeasure μ] (_hμ : μ ≠ 0) : EReal :=
  ⨅ (G : Set X) (_ : MeasurableSet G) (_ : 0 < μ G), packingDim G

end MatrixChaos
