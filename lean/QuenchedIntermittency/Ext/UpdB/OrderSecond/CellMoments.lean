module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Variance.Main.Cells
import LagrangianIntermittency.Peclet.Upper.Unit
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit

/-!
# The cells at `ν = 0`

Measurability of the moments of one cell, the face bound (11.4) of *The intermittent field* for the cell
matrices, and the spatial average as a normalized sum of the moments of the cells.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace QuenchedIntermittency

/-- The cells of the partition of `□_{-2}` are contained in `□_0`. -/
theorem order_cell_subset {d : ℕ} {N : ℤ} (hN : 2 ≤ N) (y : cellIndex d (-N) (-2)) :
    cube (latticePt (-N) y.1) (-N) ⊆ cube 0 0 := by
  have h := (cube_cellPartition (show -N ≤ -2 by omega) (0 : Vec d)).2.1 y.1 y.2
  rw [zero_add] at h
  exact h.trans (compare_cube_mono _ (by omega))

theorem order_aemeasurable_cellMoment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ξ : Vec d) (p : ℝ), 0 ≤ p → ∀ N : ℤ, 2 ≤ N → ∀ y : cellIndex d (-N) (-2),
        AEMeasurable (fun ω ↦ ENNReal.ofReal (vecNorm (matVecMul
          (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ^ p)) M.P.toMeasure := by
  obtain ⟨γA, hγA, H⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  exact ⟨γA, hγA, fun γ hγ hle M hM hrot ξ p hp N hN y ↦ (H γ hγ hle M hM hrot (-N) y.1 (order_cell_subset hN y)
    _ ((order_continuous_cellNorm ξ).rpow_const fun _ ↦ Or.inr hp)).ennreal_ofReal⟩

/-- **The face bound at `ν = 0`**: almost surely `|𝔹_Q ξ| ≤ C 3 ^ N` for all cells of scale `-N`. -/
theorem order_inviscid_face (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ N : ℤ, 2 ≤ N → ∀ᵐ ω ∂M.P.toMeasure, ∀ y : cellIndex d (-N) (-2),
        vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ≤ C * (3 : ℝ) ^ N := by
  obtain ⟨C, hC, HC⟩ := exconv_face_le d
  obtain ⟨γA, hγA, HT⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨max C 1, le_max_right .., γA, hγA, fun γ hγ hle M hM hrot ξ hξ N hN ↦ ?_⟩
  have := ivlim_neBot
  have hl : -N + 2 ≤ 0 := by omega
  have hz : latticePt (-N) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
  have hcount : Countable (cellIndex d (-N) (-2)) := inferInstance
  filter_upwards [ae_all_iff.2 fun y : cellIndex d (-N) (-2) ↦
    (HT γ hγ hle M hM hrot 0 (-N) y.1 (order_cell_subset hN y)).1] with ω hω y
  refine le_of_tendsto (((order_continuous_cellNorm ξ).tendsto _).comp (hω y)) (Eventually.of_forall fun ν ↦ ?_)
  have hy : y.1 - 0 ∈ cellIndex d (-N) (0 - 2) := by
    rw [sub_zero]
    exact y.2
  have h := (HC ν.2 hl hy ω).1 ξ
  have hB : cellMatrix ν.2 hl hy ω = cubeMatrix ν.2 0 0 (cube (latticePt (-N) y.1) (-N)) ω := by
    simpa only [hz] using (cubeMatrix_eq_cellMatrix ν.2 hl hy ω).symm
  rw [hB, hξ, mul_one, show (0 : ℤ) - -N = N by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

/-- The spatial average as the normalized sum over the cells. -/
theorem order_spatialAvg_eq {d : ℕ} [NeZero d] {N : ℤ} (hN : -N + 2 ≤ 0) [Fintype (cellIndex d (-N) (-2))]
    (p : ℝ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) hN ξ ω) = (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ *
      ∑ y : cellIndex d (-N) (-2), ENNReal.ofReal (vecNorm (matVecMul
        (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ^ p) := by
  have : Nonempty (cellIndex d (-N) (-2)) := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  exact lipeu_ofReal_cellAvg (s := cellIndex d (-N) (-2)) (fun y ↦ Real.rpow_nonneg (vecNorm_nonneg _) p)

end QuenchedIntermittency
