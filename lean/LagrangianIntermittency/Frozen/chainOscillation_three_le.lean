module

import LagrangianIntermittency.Provider.chainOscillation_three_le
public import IntermittentField.Frozen.Defs.chainOscillation

/-! # `chainOscillation_three_le`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:493`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 4.3 (`01-statements.tex:493`), last sentence: `M_{n+3}(Q) ≤ √d 3^{m−n−3}` for
`m ≥ n + 6` and every cell `Q ∈ 𝒞_n(□_{m−2})` (deterministic, every sample). -/
theorem chainOscillation_three_le (M : ABKModel d) (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (n m : ℤ) (hnm : n + 6 ≤ m) (y : Fin d → ℤ) (hy : y ∈ cellIndex d n (m - 2))
    (ω : ℤ → ShellField d) :
    chainOscillation M m ξ n y (n + 3) ω ≤ Real.sqrt d * (3 : ℝ) ^ (m - n - 3) :=
  by exact LagrangianIntermittency.Provider.chainOscillation_three_le M ξ hξ n m hnm y hy ω

end

end LagrangianIntermittency
