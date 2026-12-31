module

import IntermittentField.Provider.block_mean_startup
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.matInner
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor

/-! # `block_mean_startup`

Source: *The intermittent field*, `sections/01-statements.tex:512-545`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 4.3(7): mean and start-up (`e.block.start`). For `V = z + □_s`, `z ∈ 3^{s−2}ℤ^d`, and
`n ≤ s − 2`: `E ⨍_{Q ∈ 𝒞_n(z + □_{s−2})} 𝔹_{V,Q} = b_s I`, `|b_s − 1| ≤ C√γ ≤ 1/4`, and if
`s − n − 2 ≤ j₁h`, `E ⨍_Q |𝔹_{V,Q} − I|_F² ≤ Cγh`. -/
theorem block_mean_startup (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (s : ℤ) (z : Fin d → ℤ) (n : ℤ), n ≤ s - 2 →
      haveI := neZero_of_model M
      let S : Set (Fin d → ℤ) :=
        {y | cube (latticePt n y) n ⊆ cube (latticePt (s - 2) z) (s - 2)}
      (∀ a b : Fin d,
        Integrable (fun ω ↦ cellAvg S fun y ↦
          cubeMatrix M.nu_pos s (latticePt (s - 2) z) (cube (latticePt n y) n) ω a b)
          M.P.toMeasure ∧
        ∫ ω, cellAvg S (fun y ↦ cubeMatrix M.nu_pos s (latticePt (s - 2) z)
            (cube (latticePt n y) n) ω a b) ∂M.P.toMeasure = meanFactor M s * (1 : Mat d) a b) ∧
      |meanFactor M s - 1| ≤ C * Real.sqrt γ ∧ C * Real.sqrt γ ≤ 1 / 4 ∧
      (s - n - 2 ≤ j₁ * blockLength κ γ →
        ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦
            matInner (cubeMatrix M.nu_pos s (latticePt (s - 2) z) (cube (latticePt n y) n) ω - 1)
              (cubeMatrix M.nu_pos s (latticePt (s - 2) z) (cube (latticePt n y) n) ω - 1))
            ∂M.P.toMeasure ≤ ENNReal.ofReal (C * γ * blockLength κ γ)) :=
  by exact IntermittentField.Provider.block_mean_startup d hd cstar hcstar κ hκ

end

end IntermittentField
