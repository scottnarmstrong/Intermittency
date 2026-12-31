module

public import IntermittentField.Zero.Comparison.Defs
public import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Exponents.Oscillation.Sum.Meas
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The cell matrix converges to the inviscid cell matrix (09:1)

The `L^p` convergence `𝔹_Q^{(m,ν)} → 𝔹_Q^{(m,0)}` of `tendsto_cubeMatrix_inviscidCellMatrix` in the
form of the errors `zcomp_errB`, together with the (a.e.) measurability of the errors, which the
integral of the maximum over finitely many cells needs.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- For a cell `Q ⊆ □_m`, the error `‖𝔹_Q^{(m,ν)} − 𝔹_Q^{(m,0)}‖` is a.e. measurable in the shells
for every `ν`, and its `p`th moments tend to `0` as `ν ↓ 0`. -/
theorem zcomp_tendsto_errB (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 m →
        (∀ ν : {v : ℝ // 0 < v}, AEMeasurable (zcomp_errB m (n, y) ν) M.P.toMeasure) ∧
        ∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          ∫⁻ ω, ENNReal.ofReal (zcomp_errB m (n, y) ν ω ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γM, hγM, HM⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  refine ⟨min γA γM, lt_min hγA hγM, fun γ hγ hle M hM hrot m n y hsub ↦ ?_⟩
  have hlp := (H γ hγ (hle.trans (min_le_left _ _)) M hM hrot m n y hsub).2
  have hcub : ∀ ν : {v : ℝ // 0 < v},
      AEMeasurable (cubeMatrix ν.2 m 0 (cube (latticePt n y) n)) M.P.toMeasure := fun ν ↦
    gndesc_aemeasurable_cubeMatrix { M with nu := ν.1, nu_pos := ν.2 } m 0
      (AnomalousScaling.measurableSet_cube _ _) hsub
  have hcell : AEMeasurable (inviscidCellMatrix m (latticePt n y) n) M.P.toMeasure :=
    aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦
      HM γ hγ (hle.trans (min_le_right _ _)) M hM hrot n y hsub _ (continuous_apply_apply a b)
  refine ⟨fun ν' ↦ ?_, hlp⟩
  exact (ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable
    (aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦
      (aemeasurable_pi_iff.1 (aemeasurable_pi_iff.1 (hcub ν') a) b).sub
        (aemeasurable_pi_iff.1 (aemeasurable_pi_iff.1 hcell a) b)))

end IntermittentField
