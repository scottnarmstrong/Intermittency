module

public import AZCondensed.Frozen.Defs.conjShell
public import Algsuperdiff.Section3.Disorder.Cstar
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # `IsRotationInvariant` (Assumption 2.2) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- Assumption 2.2: for every `R ∈ O(d)`, `x ↦ R j₀(Rᵀx) Rᵀ` has the law of `j₀`. -/
def IsRotationInvariant (M : ABKModel d) : Prop :=
  ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
    Measure.map (conjShell (matTranspose R)) (ShellField.zeroShellLaw M.P).toMeasure =
      (ShellField.zeroShellLaw M.P).toMeasure

end

end AZCondensed
