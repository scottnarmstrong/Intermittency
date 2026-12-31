module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
public import IntermittentField.Frozen.Defs.signedGradientPairing
import IntermittentField.Signed.Top.Main
import IntermittentField.Frozen.inviscidSolution_sobolev
import IntermittentField.Frozen.inviscid_selection
import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar

/-! Proof of `IntermittentField.sobolevNegNorm_signedGradient_eq_top` (Theorem 3.1(c), last sentence;
`sections/07-inviscid.tex:246-247`): the pathwise argument is `sgtop_eq_top`; the almost sure inputs are
`inviscidSolution_sobolev` and `inviscid_selection`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem sobolevNegNorm_signedGradient_eq_top (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, ξ ≠ 0 →
        MatrixChaos.sobolevNegNorm (γ / 2) (fun Φ ↦ signedGradientPairing ω
          (fun x ↦ Matrix.vecMulVec (MatrixChaos.testMatrix Φ x *ᵥ ξ) ξ)) = ⊤ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hsob⟩ := IntermittentField.inviscidSolution_sobolev d hd cstar hcstar
  obtain ⟨γ₂, h₂, hsel⟩ := IntermittentField.inviscid_selection d hd cstar hcstar
  obtain ⟨γ₃, h₃, hσ⟩ := IntermittentField.existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min h₁ (lt_min h₂ h₃), fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨l₁, l₂, l₃⟩ := hle
  choose s₀ hs₀ using fun m ↦ (hσ γ hγ l₃ M hM hrot m).exists
  obtain ⟨α, κ₀, κ', C, -, -, -, hM'⟩ := hsel γ hγ l₂
  obtain ⟨-, -, hlim, hlin⟩ := hM' M hM hrot s₀ fun m ↦ (hs₀ m).2
  filter_upwards [hlim, hlin, hsob γ hγ l₁ M hM hrot] with ω h1 h2 h3 ξ hξ
  exact sgtop_eq_top hγ (fun a b ξ η ↦ h2 0 a b ξ η) (fun ξ ↦ (h1 0 ξ).1)
    (fun ξ V hV hc hn ↦ (h3 0 ξ).2 V hV hc hn) hξ

end

end IntermittentField.Provider
