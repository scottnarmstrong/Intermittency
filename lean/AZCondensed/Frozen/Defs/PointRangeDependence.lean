module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `PointRangeDependence` (Assumption 2.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- Assumption 2.1(ii), range of dependence (Assumption 2.1), with the point σ-algebras `σ(j₀(x) : x ∈ U)` on
`Ω = ℤ → ShellField d`. -/
def PointRangeDependence (M : ABKModel d) : Prop :=
  ∀ U U' : Set (Vec d), MeasurableSet U → MeasurableSet U' →
    (∀ x ∈ U, ∀ x' ∈ U', Real.sqrt d ≤ Book.Ch02.vecNorm (x - x')) →
      Indep (⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance)
        (⨆ x ∈ U', MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance)
        M.P.toMeasure

end

end AZCondensed
