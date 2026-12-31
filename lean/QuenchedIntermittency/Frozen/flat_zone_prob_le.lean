module

import QuenchedIntermittency.Provider.flat_zone_prob_le
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidSolution

/-! # `flat_zone_prob_le`

Source: *Quenched intermittency*, `sections/01-statements.tex:155-160`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 3.4 (flat zones are rare, `01-statements.tex:155–160`): `c > 0` depends only on `d` and `c*`; `γ_A` is
the threshold of *The intermittent field* (existential constants of this statement). For every open cube
`Q = x₀ + (−ℓ/2, ℓ/2)^d ⊆ A_*` with `ℓ ∈ (0, 1/9]`, `ℙ[∃ ξ ∈ 𝕊^{d−1}: u⁰_0[ξ] constant on Q] ≤ 2e·exp(−c ℓ^{2+d}/γ)`. -/
theorem flat_zone_prob_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c γA : ℝ, 0 < c ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (x₀ : Vec d) (ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 / 9 → Metric.ball x₀ (ℓ / 2) ⊆ cube 0 (-2) →
        M.P.toMeasure {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            ∃ a : ℝ, ∀ x ∈ Metric.ball x₀ (ℓ / 2), inviscidSolution 0 ξ ω x = a} ≤
          ENNReal.ofReal (2 * Real.exp 1 * Real.exp (-(c * ℓ ^ (2 + d) / γ))) :=
  by exact QuenchedIntermittency.Provider.flat_zone_prob_le d hd cstar hcstar

end

end QuenchedIntermittency
