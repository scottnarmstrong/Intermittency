module

public import AZCondensed.Frozen.Defs.rotCube
public import Mathlib.LinearAlgebra.UnitaryGroup
import AZCondensed.Model.Basic.Domains

/-! Proof of the theorem `rotCube_isDomain`.

Adapted from `AnomalousScaling/Provider/rotCube_isDomain.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Provider

noncomputable section

variable {d : ℕ}

theorem rotCube_isDomain {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (l : ℤ) : IsOpen (rotCube R x l) ∧ Bornology.IsBounded (rotCube R x l) :=
  ⟨(Model.rotCube_isDomain hR x l).1, (Model.rotCube_isDomain hR x l).2.1⟩

end

end AZCondensed.Provider
