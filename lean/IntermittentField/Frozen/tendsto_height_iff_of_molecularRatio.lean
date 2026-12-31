module

import IntermittentField.Provider.tendsto_height_iff_of_molecularRatio
public import IntermittentField.Frozen.Defs.height

/-! # `tendsto_height_iff_of_molecularRatio`

Source: *The intermittent field*, `sections/01-statements.tex:403-405`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Remark 3.14 (ii): if `ϱ_n → 0`, then `H_m(n) → λ` if and only if `γ(m − n) log 3 → λ`. -/
theorem tendsto_height_iff_of_molecularRatio (cstar : ℝ) (hcstar : 0 < cstar)
    (ν γ : ℕ → ℝ) (hν : ∀ N, 0 ≤ ν N) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (n N)) atTop (𝓝 0)) (lam : ℝ) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam) ↔
      Tendsto (fun N ↦ γ N * (m N - n N) * Real.log 3) atTop (𝓝 lam) :=
  by exact IntermittentField.Provider.tendsto_height_iff_of_molecularRatio cstar hcstar ν γ hν hγ hγ0 m n hn hϱ lam

end

end IntermittentField
