module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `PointRangeDependence` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- AZ Assumption 1.1 (ii), range of dependence, with AZ's point σ-algebras
`σ(j₀(x) : x ∈ U)` on `Ω = ℤ → ShellField d`. -/
def PointRangeDependence (M : ABKModel d) : Prop :=
  ∀ U U' : Set (Vec d), MeasurableSet U → MeasurableSet U' →
    (∀ x ∈ U, ∀ x' ∈ U', Real.sqrt d ≤ Book.Ch02.vecNorm (x - x')) →
      Indep (⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance)
        (⨆ x ∈ U', MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance)
        M.P.toMeasure

end

end AnomalousScaling
