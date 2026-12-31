module

import IntermittentField.Provider.tendsto_sub_atTop_of_height
public import IntermittentField.Frozen.Defs.height

/-! # `tendsto_sub_atTop_of_height`

Source: *The intermittent field*, `sections/01-statements.tex:403-405`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Remark 3.14 (iv): if `H_m(n) → λ > 0` along a sequence with `γ → 0`, then `m − n → ∞`. -/
theorem tendsto_sub_atTop_of_height (cstar : ℝ) (hcstar : 0 < cstar)
    (ν γ : ℕ → ℝ) (hν : ∀ N, 0 ≤ ν N) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N) (lam : ℝ) (hlam : 0 < lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    Tendsto (fun N ↦ m N - n N) atTop atTop :=
  by exact IntermittentField.Provider.tendsto_sub_atTop_of_height cstar hcstar ν γ hν hγ hγ0 m n hn lam hlam hlim

end

end IntermittentField
