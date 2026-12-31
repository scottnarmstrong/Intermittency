module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # `upperBoxDim`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:472` and `sections/12-spectra.tex:14, 38`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [EMetricSpace X]

/-- The upper box-counting dimension: the upper limit of `log N_ε(s) / log (1/ε)` as `ε ↓ 0`, where
`N_ε(s)` is the least number of points of `s` whose closed `ε`-balls cover `s` (Mathlib's
`Metric.coveringNumber`); `log 0 = -∞` gives `-∞` for `s = ∅`, and `log ∞ = ∞` gives `∞` for a set
that is not totally bounded. -/
noncomputable def upperBoxDim (s : Set X) : EReal :=
  limsup (fun ε : ℝ≥0 =>
      ENNReal.log (Metric.coveringNumber ε s : ℝ≥0∞) / (Real.log (ε⁻¹ : ℝ) : EReal))
    (𝓝[>] 0)

end MatrixChaos
