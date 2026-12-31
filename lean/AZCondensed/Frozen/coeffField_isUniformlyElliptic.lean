module

import AZCondensed.Provider.coeffField_isUniformlyElliptic
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic

/-! # `coeffField_isUniformlyElliptic` (Section 2.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `a_m` is bounded and uniformly elliptic on every bounded set when `ν > 0` (its symmetric part is `ν I`), so it
satisfies the hypotheses of Lemma 2.3. -/
theorem coeffField_isUniformlyElliptic {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (coeffField ν m ω) :=
  by exact AZCondensed.Provider.coeffField_isUniformlyElliptic hν m ω hU

end

end AZCondensed
