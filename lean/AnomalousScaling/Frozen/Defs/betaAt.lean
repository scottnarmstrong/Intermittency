module

public import AnomalousScaling.Frozen.Defs.meanInnerFactor

/-! # `betaAt` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `β(ν 3^{−γl})` with `ν = M.nu`, `γ = M.gamma`; `β_a` is the case `l = m_a`. -/
def betaAt (M : ABKModel d) (l : ℤ) : ℝ :=
  meanInnerFactor M ⟨M.nu * (3 : ℝ) ^ (-(M.gamma * l)), mul_pos M.nu_pos (by positivity)⟩

end

end AnomalousScaling
