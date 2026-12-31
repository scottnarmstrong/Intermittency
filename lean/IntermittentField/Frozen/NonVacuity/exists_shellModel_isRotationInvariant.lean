module

import IntermittentField.Provider.NonVacuity.exists_shellModel_isRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant

/-! # Non-vacuity of AZ Assumptions 1.1–1.2: `exists_shellModel_isRotationInvariant`

The assumptions of AZ can be satisfied. The model is SpontaneousStochasticity's Gaussian example
(`shellLaw_gaussianShellLaw`) with a radial profile; small `c*` only (`c* ∈ (0, c0(d)]`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions AnomalousScaling

namespace IntermittentField.NonVacuity

variable {d : ℕ}

/-- **Non-vacuity of AZ Assumptions 1.1–1.2** (hence of every model hypothesis of AZ's theorems and of *The
intermittent field*'s statements): in every dimension `d ≥ 2` there is `c0 ∈ (0, 3/2]` such that every `c* ∈ (0, c0]`,
`γ ∈ (0, 1/4]` and `ν > 0` admit an ABK model with molecular diffusivity `ν` satisfying `IsShellModel M γ c*` and
`IsRotationInvariant M`. -/
theorem exists_shellModel_isRotationInvariant (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∀ ν : ℝ, 0 < ν →
        ∃ M : ABKModel d, M.nu = ν ∧ IsShellModel M γ cstar ∧ IsRotationInvariant M :=
  by exact IntermittentField.Provider.NonVacuity.exists_shellModel_isRotationInvariant d hd

end IntermittentField.NonVacuity
