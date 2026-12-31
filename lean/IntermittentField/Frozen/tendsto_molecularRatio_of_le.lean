module

import IntermittentField.Provider.tendsto_molecularRatio_of_le
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio

/-! # `tendsto_molecularRatio_of_le`

Source: *The intermittent field*, `sections/01-statements.tex:403-405`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Remark 3.14 (iii): the molecular condition `ϱ_{n+2} ≤ C_mol/h` of AZ Theorem 1.3 gives
`ϱ_n → 0` along a sequence with `γ → 0` (`h = blockLength κ γ`). -/
theorem tendsto_molecularRatio_of_le (cstar : ℝ) (hcstar : 0 < cstar) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ)
    (ν γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) (n : ℕ → ℤ)
    (hmol : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ Cmol / blockLength κ (γ N)) :
    Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (n N)) atTop (𝓝 0) :=
  by exact IntermittentField.Provider.tendsto_molecularRatio_of_le cstar hcstar κ hκ Cmol ν γ hγ hγ0 n hmol

end

end IntermittentField
