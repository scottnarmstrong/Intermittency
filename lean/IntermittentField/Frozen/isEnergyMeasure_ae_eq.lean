module

import IntermittentField.Provider.isEnergyMeasure_ae_eq
public import IntermittentField.Frozen.Defs.IsEnergyMeasure

/-! # `isEnergyMeasure_ae_eq`

Source: *The intermittent field*, `sections/01-statements.tex:191-204, sections/01-statements.tex:208`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Two energy measures of the same law and scale agree almost surely (the limit in (e.A.measure)
is unique). -/
theorem isEnergyMeasure_ae_eq (M : ABKModel d) (m : ℤ)
    {μ μ' : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M m μ) (hμ' : IsEnergyMeasure M m μ') :
    ∀ᵐ ω ∂M.P.toMeasure, μ ω = μ' ω :=
  by exact IntermittentField.Provider.isEnergyMeasure_ae_eq M m hμ hμ'

end

end IntermittentField
