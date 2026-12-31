module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Cubes.Equipartition.Core
import LagrangianIntermittency.Cubes.Equipartition.Rate

/-! Proof of the theorem `LagrangianIntermittency.dissipation_equipartition_two` (Lemma 4.2,
`sections/01-statements.tex:481`): `K = 2` of `liequi_core`, with `η^{1/2} + η + η² ≤ 3 η^{1/2}` for `η ≤ 1`
(`liequi_rate_two`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem dissipation_equipartition_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let X : (ℤ → ShellField d) → ℝ := fun ω ↦
        ⨆ y : cellIndex d (m - 2) m,
          |dissipation M m (cube (latticePt (m - 2) y) (m - 2)) ξ ω / sigmaBar M m - 1|
      AEMeasurable X M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ)) := by
  obtain ⟨A, γ₀, hA, hγ₀, hcore⟩ := liequi_core d hd cstar hcstar 2 le_rfl
  obtain ⟨c₁, hc₁, hrate⟩ := liequi_rate_two hA (show 0 < 21 * (3 : ℝ) ^ (d * 2) + 3 by positivity)
  refine ⟨3 * (21 * (3 : ℝ) ^ (d * 2) + 3) * Real.sqrt A, min γ₀ c₁, by positivity,
    lt_min hγ₀ hc₁, fun γ hγ hγc M hM hRot m ξ hξ ↦ ?_⟩
  obtain ⟨hm, hint⟩ := hcore γ hγ (hγc.trans (min_le_left _ _)) M hM hRot m (m - 2) (by norm_num) ξ hξ
  exact ⟨hm, hint.trans (ENNReal.ofReal_le_ofReal (hrate γ hγ (hγc.trans (min_le_right _ _))))⟩

end LagrangianIntermittency.Provider
