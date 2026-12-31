module

public import AnomalousScaling.Frozen.Defs.rotCube
public import Mathlib.LinearAlgebra.UnitaryGroup
import AnomalousScaling.Model.Basic.Domains

/-! Proof of the theorem `rotCube_isDomain`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem rotCube_isDomain {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
    (l : ℤ) : IsOpen (rotCube R x l) ∧ Bornology.IsBounded (rotCube R x l) ∧
      (rotCube R x l).Nonempty := by
  exact Model.rotCube_isDomain hR x l

end

end AnomalousScaling.Provider
