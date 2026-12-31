module

import AZCondensed.Provider.rotCube_isDomain
public import AZCondensed.Frozen.Defs.rotCube
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # `rotCube_isDomain` (Section 2.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- Rotated cubes are bounded open sets. -/
theorem rotCube_isDomain {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (l : ℤ) : IsOpen (rotCube R x l) ∧ Bornology.IsBounded (rotCube R x l) :=
  by exact AZCondensed.Provider.rotCube_isDomain hR x l

end

end AZCondensed
