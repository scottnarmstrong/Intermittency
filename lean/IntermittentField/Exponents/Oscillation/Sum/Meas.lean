module

public import IntermittentField.Exponents.Oscillation.Limit
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts

/-!
# Measurability of the cell matrices of `u⁰_0` (08:178)

`ω ↦ 𝔹_Q(ω)` is the almost sure limit as `ν ↓ 0` of the measurable `ω ↦ 𝔹^{(m,ν)}_Q(ω)` (Theorem 3.1(b)).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- A continuous function of the inviscid cell matrix of a cell of `□_m` is a.e. measurable in the shells. -/
theorem exosc_aemeasurable_cellMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {m : ℤ} (n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 m → ∀ G : Mat d → ℝ, Continuous G →
        AEMeasurable (fun ω ↦ G (inviscidCellMatrix m (latticePt n y) n ω)) M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot m n y hsub G hG ↦ ?_⟩
  let ν : ℕ → {v : ℝ // 0 < v} := fun j ↦ ⟨1 / ((j : ℝ) + 1), by positivity⟩
  have hseq : Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))⟩)
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun j ω ↦
    G (cubeMatrix (ν j).2 m 0 (cube (latticePt n y) n) ω)) (fun j ↦ ?_) (((H γ hγ hle M hM hrot m n y hsub).1).mono
      fun ω h ↦ (hG.tendsto _).comp (h.comp hseq))
  exact hG.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix
    { M with nu := (ν j).1, nu_pos := (ν j).2 } m 0 (measurableSet_cube _ _) hsub)

end IntermittentField
