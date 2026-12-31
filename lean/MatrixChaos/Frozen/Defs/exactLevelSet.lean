module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim

/-! # `exactLevelSet`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:470-472`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [PseudoMetricSpace X] [MeasurableSpace X]

/-- The exact level set `E_μ(α; V) := {x ∈ V : dim_loc(μ,x) = Dim_loc(μ,x) = α}` (e.ch.level). -/
def exactLevelSet [OpensMeasurableSpace X] (μ : Measure X) (α : ℝ) (V : Set X) (_hV : IsOpen V) : Set X :=
  {x | x ∈ V ∧ lowerLocalDim μ x = α ∧ upperLocalDim μ x = α}

end MatrixChaos
