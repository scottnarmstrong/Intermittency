module

import IntermittentField.Provider.integral_sobolevPairing_signedGradient
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import MatrixChaos.Frozen.Defs.testMatrix
public import IntermittentField.Frozen.Defs.signedGradientPairing
public import IntermittentField.Frozen.Defs.sobolevPairing

/-! # `integral_sobolevPairing_signedGradient`

Source: *The intermittent field*, `sections/01-statements.tex:186, sections/07-inviscid.tex:184`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(c) (`01-statements.tex:186`) with its meaning (07:184): with `b_γ` the constant of (b)
(`E 𝔹^{(0,0)}_{A_*} = b_γ I`), for `γ/2 < s < 1/2` the `H^{−s}`–`H^s` pairing of `𝟙_D J⁰₀` with `𝟙_{A_*}` exists
almost surely (entry `(i, k)`: the pairing with `𝟙_{A_*} E_{ik}`), and
`E⟨M_γ, 𝟙_{A_*}⟩ = E[b_γ⁻¹ ⟨𝟙_D J⁰₀, 𝟙_{A_*}⟩] = |A_*| I`. -/
theorem integral_sobolevPairing_signedGradient (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℝ, (∀ i j : Fin d,
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure = b * (1 : Mat d) i j) ∧
      ∀ s : ℝ, γ / 2 < s → s < 1 / 2 →
        let P : (ℤ → ShellField d) → Fin d → Fin d → ℝ := fun ω i k ↦
          sobolevPairing s (fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ))
            (fun x ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
              (fun _ ↦ Matrix.single i k (1 : ℝ)) x)
        (∀ᵐ ω ∂M.P.toMeasure, ∀ i k, IsSobolevPairing s
          (fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ))
          (fun x ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
            (fun _ ↦ Matrix.single i k (1 : ℝ)) x) (P ω i k)) ∧
        ∀ i k, Integrable (fun ω ↦ P ω i k) M.P.toMeasure ∧
          ∫ ω, b⁻¹ * P ω i k ∂M.P.toMeasure =
            (volume (cube (0 : Vec d) (-2))).toReal * (1 : Mat d) i k :=
  by exact IntermittentField.Provider.integral_sobolevPairing_signedGradient d hd cstar hcstar

end

end IntermittentField
