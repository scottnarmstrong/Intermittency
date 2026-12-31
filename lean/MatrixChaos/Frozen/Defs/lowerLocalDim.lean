module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # `lowerLocalDim`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:472`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [PseudoMetricSpace X] [MeasurableSpace X]

/-- The lower local dimension `dim_loc(μ, x)`: the lower limit of `log μ(B(x,r)) / log r` as
`r ↓ 0`, with `log 0 := -∞` (`01-statements.tex:472`). -/
noncomputable def lowerLocalDim [OpensMeasurableSpace X] (μ : Measure X) (x : X) : EReal :=
  liminf (fun r : ℝ => ENNReal.log (μ (Metric.ball x r)) / (Real.log r : EReal)) (𝓝[>] 0)

end MatrixChaos
