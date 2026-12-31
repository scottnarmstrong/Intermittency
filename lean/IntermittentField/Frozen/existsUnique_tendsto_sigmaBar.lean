module

import IntermittentField.Provider.existsUnique_tendsto_sigmaBar
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar

/-! # `existsUnique_tendsto_sigmaBar`

Source: *The intermittent field*, `sections/01-statements.tex:167-169`. -/

public section

open Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

/-- Theorem 3.1, first assertion (`01-statements.tex:169`): for `γ ≤ γ_A` the limit
`σ̄_m(0) = lim_{ν↓0} σ̄_m(ν)` exists and is positive, for every `m`. This is SS Theorem 1.5
(`SpontaneousStochasticity.inviscidEffectiveDiffusivity`, its `s0 m`): SS's `effectiveDiffusivity M.P hP m ν`
is `Annealed.sigmaBar` of the same model, i.e. AZ's `sigmaBar { M with nu := ν }` (by `rfl`). -/
theorem existsUnique_tendsto_sigmaBar (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℤ, ∃! s : ℝ, 0 < s ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 s) :=
  by exact IntermittentField.Provider.existsUnique_tendsto_sigmaBar d hd cstar hcstar

end IntermittentField
