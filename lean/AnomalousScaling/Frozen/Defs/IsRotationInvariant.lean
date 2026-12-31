module

public import AnomalousScaling.Frozen.Defs.conjShell
public import Algsuperdiff.Section3.Disorder.Cstar
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # `IsRotationInvariant` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- AZ Assumption 1.2: for every `R ∈ O(d)`, `x ↦ R j₀(Rᵀx) Rᵀ` has the law of `j₀`. -/
def IsRotationInvariant (M : ABKModel d) : Prop :=
  ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
    Measure.map (conjShell (matTranspose R)) (ShellField.zeroShellLaw M.P).toMeasure =
      (ShellField.zeroShellLaw M.P).toMeasure

end

end AnomalousScaling
