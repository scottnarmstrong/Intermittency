module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Inviscid.Cells.Limit

/-! Proof of the theorem `IntermittentField.tendsto_cubeMatrix_inviscidCellMatrix`
(`sections/01-statements.tex:179-184`), from `Inviscid/Cells/Limit.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_cubeMatrix_inviscidCellMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 m →
        (∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω) (comap Subtype.val (𝓝[>] 0))
            (𝓝 (inviscidCellMatrix m (latticePt n y) n ω))) ∧
        ∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
          ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
            (cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω -
              inviscidCellMatrix m (latticePt n y) n ω) ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  exact IntermittentField.ivcells_tendsto_cubeMatrix d hd cstar hcstar

end

end IntermittentField.Provider
