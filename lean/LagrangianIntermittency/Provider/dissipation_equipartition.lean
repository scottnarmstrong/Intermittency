module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Cubes.Equipartition.Core
import LagrangianIntermittency.Cubes.Equipartition.Rate
import LagrangianIntermittency.Cubes.Equipartition.Small

/-! Proof of the theorem `LagrangianIntermittency.dissipation_equipartition` (Lemma 4.2,
`sections/01-statements.tex:476-480`): the bound `(21·3^{dK} + 3)(η^{1/2} + η + η²)`, `η = A √γ |log γ|`, of
`liequi_core` tends to zero with `γ` at fixed `K` (`liequi_rate_one`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem dissipation_equipartition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ∃ γKε : ℝ, 0 < γKε ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γKε →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let X : (ℤ → ShellField d) → ℝ := fun ω ↦
        ⨆ y : cellIndex d (m - K) m,
          |dissipation M m (cube (latticePt (m - K) y) (m - K)) ξ ω / sigmaBar M m - 1|
      AEMeasurable X M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure ≤ ENNReal.ofReal ε := by
  intro K hK ε hε
  obtain ⟨A, γ₀, hA, hγ₀, hcore⟩ := liequi_core d hd cstar hcstar K hK
  obtain ⟨γ₁, hγ₁, hrate⟩ := liequi_rate_one hA (show 0 < 21 * (3 : ℝ) ^ (d * K) + 3 by positivity) hε
  refine ⟨min γ₀ γ₁, lt_min hγ₀ hγ₁, fun γ hγ hγc M hM hRot m ξ hξ ↦ ?_⟩
  obtain ⟨hm, hint⟩ := hcore γ hγ (hγc.trans (min_le_left _ _)) M hM hRot m (m - K) (by omega) ξ hξ
  exact ⟨hm, hint.trans (ENNReal.ofReal_le_ofReal (hrate γ hγ (hγc.trans (min_le_right _ _))))⟩

end LagrangianIntermittency.Provider
