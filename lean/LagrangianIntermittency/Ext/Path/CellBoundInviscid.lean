module

public import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
public import LagrangianIntermittency.Ext.Path.CellBound
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Dimension.Cells

/-! # The bound `|𝔹_Q ξ| ≤ d 3^{m-n}` at zero viscosity (§9, Step 3, for *The multifractal structure* §12)

The viscous bound `cellMatrix_apply_le` holds at every `ν > 0` for every sample, so it passes to the
almost sure limit `𝔹_Q^{(m,ν)} → 𝔹_Q^{(m,0)}` of `IntermittentField.tendsto_cubeMatrix_inviscidCellMatrix`,
under that theorem's hypotheses. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField

namespace LagrangianIntermittency.Ext.Path

/-- **The inviscid cell matrices satisfy `|𝔹_Q^{(m,0)} ξ| ≤ d 3^{m-n}`**, almost surely and
simultaneously for all unit vectors `ξ`, for every cell of `𝒞_n(□_{m-2})`; the smallness of `γ` and
the hypotheses on `M` are those of `IntermittentField.tendsto_cubeMatrix_inviscidCellMatrix`. -/
theorem inviscidCellMatrix_apply_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m n : ℤ) (z : Fin d → ℤ), n + 2 ≤ m → z ∈ cellIndex d n (m - 2) →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
          vecNorm (matVecMul (inviscidCellMatrix m (latticePt n z) n ω) ξ) ≤
            d * (3 : ℝ) ^ (m - n) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, h⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ0 hγ M hM hrot m n z hnm hz ↦ ?_⟩
  have hsub : cube (latticePt n z) n ⊆ cube (0 : Vec d) m := by
    rw [Dimension.cube_eq_ball]
    exact Metric.ball_subset_closedBall.trans ((liface_closedBall_subset hnm hz).trans
      (compare_cube_mono 0 (by omega)))
  filter_upwards [((h γ hγ0 hγ M hM hrot m n z hsub).1)] with ω hω ξ hξ
  have hc : Continuous fun A : Mat d ↦ vecNorm (matVecMul A ξ) :=
    rootNear_continuous_vecNorm.comp (by unfold matVecMul; fun_prop)
  have : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot :=
    comap_neBot fun t ht ↦ by
      obtain ⟨x, hx, hxp⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ t from ht).and self_mem_nhdsWithin).exists
      exact ⟨⟨x, hxp⟩, hx⟩
  refine le_of_tendsto ((hc.tendsto _).comp hω) (Eventually.of_forall fun ν ↦ ?_)
  exact cellMatrix_apply_le { M with nu := ν.1, nu_pos := ν.2 } hnm hz ω hξ

end LagrangianIntermittency.Ext.Path
