module

import AnomalousScaling.Provider.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic

/-! # `coeffField_isUniformlyElliptic` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `a_m` is uniformly elliptic on every bounded set when `ν > 0`. -/
theorem coeffField_isUniformlyElliptic {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (coeffField ν m ω) :=
  by exact AnomalousScaling.Provider.coeffField_isUniformlyElliptic hν m ω hU

end

end AnomalousScaling
