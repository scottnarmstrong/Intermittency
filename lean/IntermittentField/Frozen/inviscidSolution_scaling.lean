module

import IntermittentField.Provider.inviscidSolution_scaling
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import SpontaneousStochasticity.Shell.Actions
public import IntermittentField.Frozen.Defs.inviscidSolution

/-! # `inviscidSolution_scaling`

Source: *The intermittent field*, `sections/01-statements.tex:179-184`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(b), exact self-similarity (e.A.scaling, `01-statements.tex:181`): `T_k` (SS's
`Shell.dilate γ k`) preserves `ℙ`, and almost surely, for all `m, k, ξ` and `y ∈ □̄_m`,
`3^{−k} u⁰_{m+k}[ξ](3^k y; ω) = u⁰_m[ξ](y; T_k ω)`. -/
theorem inviscidSolution_scaling (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ k : ℤ, MeasurePreserving (SpontaneousStochasticity.Shell.dilate γ k) M.P.toMeasure
        M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m k : ℤ) (ξ : Vec d), ∀ y ∈ closure (cube 0 m),
        ((3 : ℝ) ^ k)⁻¹ * inviscidSolution (m + k) ξ ω ((3 : ℝ) ^ k • y) =
          inviscidSolution m ξ (SpontaneousStochasticity.Shell.dilate γ k ω) y :=
  by exact IntermittentField.Provider.inviscidSolution_scaling d hd cstar hcstar

end

end IntermittentField
