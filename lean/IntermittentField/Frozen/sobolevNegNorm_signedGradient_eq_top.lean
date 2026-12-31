module

import IntermittentField.Provider.sobolevNegNorm_signedGradient_eq_top
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
public import IntermittentField.Frozen.Defs.signedGradientPairing

/-! # `sobolevNegNorm_signedGradient_eq_top`

Source: *The intermittent field*, `sections/01-statements.tex:189`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(c), last sentence (`01-statements.tex:189`): almost surely,
`𝟙_D J⁰₀ ξ ∉ H^{−γ/2}(ℝ^d)` for every `ξ ≠ 0`; the vector field `𝟙_D J⁰₀ ξ` is represented by the
matrix field `(𝟙_D J⁰₀ ξ) ξᵀ`, whose pairing with `Φ` is `⟨𝟙_D J⁰₀, (Φ ξ) ξᵀ⟩` and whose norm is
`|ξ| ‖𝟙_D J⁰₀ ξ‖` (`⊤` iff `‖𝟙_D J⁰₀ ξ‖ = ⊤`). -/
theorem sobolevNegNorm_signedGradient_eq_top (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, ξ ≠ 0 →
        MatrixChaos.sobolevNegNorm (γ / 2) (fun Φ ↦ signedGradientPairing ω
          (fun x ↦ Matrix.vecMulVec (MatrixChaos.testMatrix Φ x *ᵥ ξ) ξ)) = ⊤ :=
  by exact IntermittentField.Provider.sobolevNegNorm_signedGradient_eq_top d hd cstar hcstar

end

end IntermittentField
