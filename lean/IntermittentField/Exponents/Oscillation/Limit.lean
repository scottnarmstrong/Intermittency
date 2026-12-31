module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Startup
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts

/-!
# The sum over the cells meeting a set: measurability and the limit `ν ↓ 0` (08:178-180)
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem exosc_continuous_vecDot_mulVec (e' ξ : Vec d) : Continuous fun B : Mat d ↦ vecDot e' (matVecMul B ξ) := by
  unfold vecDot matVecMul
  fun_prop

/-- A cell of scale `-k`, `k ≥ 2`, which meets `½D` lies in `□_0`. -/
theorem exosc_cell_subset {k : ℤ} (hk : 2 ≤ k) {c : Fin d → ℤ}
    (h : (cube (latticePt (-k) c) (-k) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty) :
    cube (latticePt (-k) c) (-k) ⊆ cube 0 0 := by
  obtain ⟨x, hxc, hxb⟩ := h
  intro z hz
  rw [mem_cube_iff_norm_sub_lt] at hxc hz ⊢
  have h3 : (3 : ℝ) ^ (-k) ≤ 3 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h4 : ‖z - x‖ < 1 / 9 := by
    calc ‖z - x‖ = ‖(z - latticePt (-k) c) - (x - latticePt (-k) c)‖ := by congr 1; abel
      _ ≤ ‖z - latticePt (-k) c‖ + ‖x - latticePt (-k) c‖ := norm_sub_le _ _
      _ < 3 ^ (-k) / 2 + 3 ^ (-k) / 2 := add_lt_add hz hxc
      _ ≤ 1 / 9 := by norm_num at h3 ⊢; linarith
  calc ‖z - 0‖ = ‖(z - x) + x‖ := by simp
    _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
    _ < 1 / 9 + 1 / 4 := add_lt_add h4 (mem_ball_zero_iff.1 hxb)
    _ ≤ (3 : ℝ) ^ (0 : ℤ) / 2 := by norm_num

/-- The cells of scale `-k` in `□_0` which meet `W`: a finite set. -/
theorem exosc_finite_cellsIn (k : ℤ) (W : Set (Vec d)) :
    {y ∈ cellIndex d (-k) 0 | (cube (latticePt (-k) y) (-k) ∩ W).Nonempty}.Finite :=
  (finite_cellIndex d _ 0).subset fun _ hy ↦ hy.1

/-- The cells of scale `-k` which meet `½D`: a finite set. -/
theorem exosc_finite_cells (k : ℤ) : {y ∈ cellIndex d (-k) 0 |
    (cube (latticePt (-k) y) (-k) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty}.Finite :=
  exosc_finite_cellsIn k _

/-- Almost surely, the finite sum over the cells meeting `W` converges as `ν ↓ 0` (Theorem 3.1(b)). -/
theorem exosc_ae_tendsto_gen (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (k : ℤ), 0 ≤ k → ∀ (W : Set (Vec d)) (e' ξ : Vec d) {p : ℝ}, 0 < p → ∀ c : ℝ,
      ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        ∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 |
          (cube (latticePt (-k) y) (-k) ∩ W).Nonempty},
          c * |vecDot e' (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-k) y) (-k)) ω) ξ)| ^ p)
        (comap Subtype.val (𝓝[>] 0))
        (𝓝 (∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 |
          (cube (latticePt (-k) y) (-k) ∩ W).Nonempty},
          c * |vecDot e' (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ)| ^ p)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot k hk W e' ξ p hp c ↦ ?_⟩
  set Y := {y ∈ cellIndex d (-k) 0 |
    (cube (latticePt (-k) y) (-k) ∩ W).Nonempty} with hY
  have hYf : Y.Finite := exosc_finite_cellsIn k W
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ y ∈ Y, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      cubeMatrix ν.2 0 0 (cube (latticePt (-k) y) (-k)) ω) (comap Subtype.val (𝓝[>] 0))
      (𝓝 (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω)) := by
    have := ae_all_iff.2 fun y : Fin d → ℤ ↦ show ∀ᵐ ω ∂M.P.toMeasure, y ∈ Y → Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      cubeMatrix ν.2 0 0 (cube (latticePt (-k) y) (-k)) ω) (comap Subtype.val (𝓝[>] 0))
      (𝓝 (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω)) from by
      by_cases hy : y ∈ Y
      · have hsub : cube (latticePt (-k) y) (-k) ⊆ cube 0 0 := by
          have h := hy.1
          rwa [← gndesc_cellIndex_eq (by omega : -k ≤ 0)] at h
        exact ((H γ hγ hle M hM hrot 0 (-k) y hsub).1).mono fun ω h _ ↦ h
      · exact Filter.Eventually.of_forall fun ω h ↦ absurd h hy
    exact this.mono fun ω h y hy ↦ h y hy
  filter_upwards [hall] with ω hω
  simp only [finsum_mem_eq_finite_toFinset_sum _ hYf]
  refine tendsto_finsetSum _ fun y hy ↦ ?_
  have hc := (exosc_continuous_vecDot_mulVec e' ξ).abs.rpow_const (fun _ ↦ Or.inr hp.le)
  exact ((hc.const_smul c).tendsto _).comp (hω y (hYf.mem_toFinset.1 hy))

/-- Almost surely, the finite sum over the cells meeting `½D` converges as `ν ↓ 0` (Theorem 3.1(b)). -/
theorem exosc_ae_tendsto (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (k : ℤ), 2 ≤ k → ∀ (e' ξ : Vec d) {p : ℝ}, 0 < p → ∀ c : ℝ,
      ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        ∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 |
          (cube (latticePt (-k) y) (-k) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
          c * |vecDot e' (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt (-k) y) (-k)) ω) ξ)| ^ p)
        (comap Subtype.val (𝓝[>] 0))
        (𝓝 (∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 |
          (cube (latticePt (-k) y) (-k) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
          c * |vecDot e' (matVecMul (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ξ)| ^ p)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := exosc_ae_tendsto_gen d hd cstar hcstar
  exact ⟨γA, hγA, fun γ hγ hle M hM hrot k hk e' ξ p hp c ↦
    H γ hγ hle M hM hrot k (by omega) _ e' ξ hp c⟩

/-- The weighted sum over the cells meeting `W` is a.e. measurable in the shells. -/
theorem exosc_aemeasurable_sum_gen [NeZero d] (M : ABKModel d) {k : ℤ} (hk : 0 ≤ k) (W : Set (Vec d))
    (e' ξ : Vec d) {p : ℝ}
    (hp : 0 ≤ p) (c : ℝ) :
    AEMeasurable (fun ω ↦ ∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 |
          (cube (latticePt (-k) y) (-k) ∩ W).Nonempty},
          c * |vecDot e' (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt (-k) y) (-k)) ω) ξ)| ^ p)
      M.P.toMeasure := by
  simp only [finsum_mem_eq_finite_toFinset_sum _ (exosc_finite_cellsIn (d := d) k W)]
  refine Finset.aemeasurable_fun_sum (f := fun y ω ↦ c * |vecDot e' (matVecMul (cubeMatrix M.nu_pos 0 0
    (cube (latticePt (-k) y) (-k)) ω) ξ)| ^ p) _ fun y hy ↦ ?_
  have hy' := (exosc_finite_cellsIn (d := d) k W).mem_toFinset.1 hy
  have hc : Continuous fun B : Mat d ↦ c * |vecDot e' (matVecMul B ξ)| ^ p := by
    exact continuous_const.mul ((exosc_continuous_vecDot_mulVec e' ξ).abs.rpow_const (fun _ ↦ Or.inr hp))
  have hsub : cube (latticePt (-k) y) (-k) ⊆ cube 0 0 := by
    have h := hy'.1
    rwa [← gndesc_cellIndex_eq (by omega : -k ≤ 0)] at h
  exact hc.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M 0 0
    (measurableSet_cube _ _) hsub)

/-- The weighted sum over the cells meeting `½D` is a.e. measurable in the shells. -/
theorem exosc_aemeasurable_sum [NeZero d] (M : ABKModel d) {k : ℤ} (hk : 2 ≤ k) (e' ξ : Vec d) {p : ℝ}
    (hp : 0 ≤ p) (c : ℝ) :
    AEMeasurable (fun ω ↦ ∑ᶠ y ∈ {y ∈ cellIndex d (-k) 0 |
          (cube (latticePt (-k) y) (-k) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
          c * |vecDot e' (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt (-k) y) (-k)) ω) ξ)| ^ p)
      M.P.toMeasure :=
  exosc_aemeasurable_sum_gen M (by omega) _ e' ξ hp c

end IntermittentField
