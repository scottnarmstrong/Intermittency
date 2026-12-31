module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # `partitionExponent`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:467-472`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [MeasurableSpace X]

/-- The triadic partition exponent `T_N(q; μ, 𝒬) := -(1/N) log₃ Σ_{Q ∈ 𝒬} μ(Q)^q` of a finite family
of cells `𝒬` (e.ch.Z), with `0^q := 0` for `q > 0` and `0^q := ∞` for `q < 0` (`ENNReal.rpow`) and
`log 0 := -∞`. The depth is positive and the order is nonzero. -/
noncomputable def partitionExponent (μ : Measure X) (q : ℝ) (𝒬 : Finset (Set X))
    (N : ℕ) (_hN : 0 < N) (_hq : q ≠ 0) (_h𝒬 : 𝒬.Nonempty)
    (_hBorel : ∀ Q ∈ 𝒬, MeasurableSet Q) : EReal :=
  -ENNReal.log (∑ Q ∈ 𝒬, μ Q ^ q) / ((N * Real.log 3 : ℝ) : EReal)

end MatrixChaos
