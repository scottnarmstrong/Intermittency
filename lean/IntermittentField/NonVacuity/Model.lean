module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw

/-!
# ABK models from shell laws (non-vacuity of AZ Assumptions 1.1–1.2)

`Disorder.cstar M` depends on the law `M.P` only, so an ABK model with any molecular diffusivity `ν > 0` is
obtained from a shell law (`exists_abkModel_of_shellLaw`).  This transports SpontaneousStochasticity's `ν`-free
shell laws to every `ν`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions SpontaneousStochasticity

namespace IntermittentField.NonVacuity

variable {d : ℕ}

/-- An ABK model with law `P` and any diffusivity `ν > 0` exists as soon as `P` is a shell law. -/
theorem exists_abkModel_of_shellLaw {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (ν : ℝ) (hν : 0 < ν) :
    ∃ M : ABKModel d, M.nu = ν ∧ M.gamma = γ ∧ M.P = P ∧ Disorder.cstar M = cstar := by
  obtain ⟨h0, j1, j2, j3, j4, hc⟩ := hP
  exact ⟨⟨ν, hν, γ, P, h0, j1, j2, j3, j4⟩, rfl, rfl, rfl, hc⟩

end IntermittentField.NonVacuity
