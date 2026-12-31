module

import IntermittentField.Provider.inviscidSolution_sobolev
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import IntermittentField.Frozen.Defs.inviscidSolution

/-! # `inviscidSolution_sobolev`

Source: *The intermittent field*, `sections/01-statements.tex:186-189`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(c), last sentence but one (`01-statements.tex:188`): almost surely, for all `m` and `ξ`,
`u⁰_m[ξ] ∈ H^r(□_m)` for every `r < 1 − γ/2` (an `H^r(ℝ^d)` function equal to it a.e. on `□_m`, SS's
Bessel-potential norm `HasSobolevNormLE`), and `u⁰_m[ξ] ∉ H^{1−γ/2}_loc(V)` (SS's `MemLocalSobolev`) for every
connected open `V ⊆ □_m` on which it is not constant. -/
theorem inviscidSolution_sobolev (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d),
        (∀ r : ℝ, r < 1 - γ / 2 → ∃ (f : Vec d → ℝ) (C : ℝ),
          SpontaneousStochasticity.HasSobolevNormLE r f C ∧
          f =ᵐ[volume.restrict (cube 0 m)] inviscidSolution m ξ ω) ∧
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)) ⊆ cube 0 m →
          IsConnected (V : Set (Vec d)) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) →
          ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) :=
  by exact IntermittentField.Provider.inviscidSolution_sobolev d hd cstar hcstar

end

end IntermittentField
