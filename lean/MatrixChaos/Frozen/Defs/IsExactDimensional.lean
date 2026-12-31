module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim

/-! # `IsExactDimensional`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:470-472`.

A general definition, used in §4.4 and §12, in *Quenched intermittency* and in *The multifractal structure*. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {X : Type*}

variable [PseudoMetricSpace X] [MeasurableSpace X]

/-- `μ` is exact dimensional of dimension `s`: its local dimensions equal `s` at `μ`-almost every
point (`01-statements.tex:472`). -/
def IsExactDimensional [OpensMeasurableSpace X] (μ : Measure X) (s : ℝ) : Prop :=
  ∀ᵐ x ∂μ, lowerLocalDim μ x = s ∧ upperLocalDim μ x = s

end MatrixChaos
