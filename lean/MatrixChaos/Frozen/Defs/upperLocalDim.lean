module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # `upperLocalDim`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:472`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [PseudoMetricSpace X] [MeasurableSpace X]

/-- The upper local dimension `Dim_loc(μ, x)`: the upper limit of `log μ(B(x,r)) / log r` as
`r ↓ 0`, with `log 0 := -∞` (`01-statements.tex:472`). -/
noncomputable def upperLocalDim [OpensMeasurableSpace X] (μ : Measure X) (x : X) : EReal :=
  limsup (fun r : ℝ => ENNReal.log (μ (Metric.ball x r)) / (Real.log r : EReal)) (𝓝[>] 0)

end MatrixChaos
