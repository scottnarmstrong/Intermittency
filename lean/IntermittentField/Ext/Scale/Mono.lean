module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Conventions.Step.Mono

/-!
# Refinement monotonicity of `𝒮⁰_p(N)` for every `p ≥ 1` (§11.1, `08-exponents.tex:24-26`)

This module retains the name used by the joining argument.
-/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

/-- `𝒮⁰_p(N) ≤ 𝒮⁰_p(N + 1)` for every `p ≥ 1`. -/
theorem scale_inviscidStructureFn_mono (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p → ∀ (N : ℤ) (hN : 2 ≤ N),
        inviscidStructureFn M e' p N hN ≤ inviscidStructureFn M e' p (N + 1) (by omega) :=
  exconv_inviscidStructureFn_mono_of_one_le d hd cstar hcstar

end IntermittentField
