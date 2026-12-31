module

public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
import AZCondensed.Model.Basic.Elliptic

/-! Proof of the theorem `coeffField_isUniformlyElliptic`.

Adapted from `AnomalousScaling/Provider/coeffField_isUniformlyElliptic.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Provider

noncomputable section

variable {d : ℕ}

theorem coeffField_isUniformlyElliptic {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (coeffField ν m ω) := by
  exact Model.coeffField_isUniformlyElliptic hν m ω hU

end

end AZCondensed.Provider
