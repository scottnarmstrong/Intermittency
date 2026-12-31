module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
import IntermittentField.Inviscid.MeasureProps.Props.Main
import IntermittentField.Inviscid.MeasureProps.Pos.Main

/-! Proof of the theorem `IntermittentField.isEnergyMeasure_properties`
(`sections/01-statements.tex:191-204`): the clauses 1, 2 and 5 are `ivprop_basic_clauses`
(`Inviscid/MeasureProps/Props/`), the clauses 3 and 4 are `ivpos_clauses` (`Inviscid/MeasureProps/Pos/`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem isEnergyMeasure_properties (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) ∧
      (∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ closure (cube 0 0) →
        (∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
          ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
            ((ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) • (Matrix.of fun a b ↦
                ∫ x in Metric.ball c r,
                  ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) -
              μ ω (Metric.ball c r)) ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (Metric.ball c r)) = 0) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ V : Set (Vec d), IsOpen V → IsConnected V → V ⊆ cube 0 0 →
        ∀ ξ : Vec d, (¬ ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a) →
          0 < vecDot ξ (matVecMul (μ ω V) ξ)) ∧
      (∀ᵐ ω ∂M.P.toMeasure, (μ ω (cube 0 0)).PosDef) ∧
      ∃ δ : ℝ, |δ| ≤ C * Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ) ∧ ∀ a b : Fin d,
        Integrable (fun ω ↦ μ ω (cube 0 0) a b) M.P.toMeasure ∧
        ∫ ω, μ ω (cube 0 0) a b ∂M.P.toMeasure = (1 + δ) * (1 : Mat d) a b := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, hbasic⟩ := IntermittentField.ivprop_basic_clauses d cstar hcstar.1
  obtain ⟨γ₂, hγ₂, hpos⟩ := IntermittentField.ivpos_clauses d hd cstar hcstar
  refine ⟨C, min γ₁ γ₂, hC, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  obtain ⟨hb1, hb2, hb5⟩ := hbasic γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ
  obtain ⟨c3, c4⟩ := hpos γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ
  exact ⟨hb1, hb2, c3, c4, hb5⟩

end

end IntermittentField.Provider
