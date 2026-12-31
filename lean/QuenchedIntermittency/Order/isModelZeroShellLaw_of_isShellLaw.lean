module

public import QuenchedIntermittency.Frozen.Defs.IsModelZeroShellLaw
public import QuenchedIntermittency.Frozen.Defs.IsShellLaw

/-! # `isModelZeroShellLaw_of_isShellLaw`

Source: *Quenched intermittency*, `sections/01-statements.tex:356`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- A law of the shell is the zero-shell marginal of a model (take `γ = 1/4`). -/
theorem isModelZeroShellLaw_of_isShellLaw {cstar : ℝ} {ρ : ProbabilityMeasure (ShellField d)}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hρ : IsShellLaw cstar ρ) : IsModelZeroShellLaw cstar ρ := by
  obtain ⟨M, hM, hrot, hzero⟩ := hρ (1 / 4) (by norm_num) le_rfl
  exact ⟨hcstar, M, ⟨rfl, hM.2⟩, hrot, hzero⟩

end

end QuenchedIntermittency
