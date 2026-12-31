module

public import QuenchedIntermittency.Moments.Window.Spatial.Factors
public import IntermittentField.Frozen.Defs.chainOscillation
import AnomalousScaling.Frozen.memLp_affine_sub
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Cells.Structure
import Mathlib.Tactic.Linarith

/-! # Cubes for near-scale moment comparison

The enlarged replacement cube lies inside the oscillation cube of each cell
in the inner window, as in the proof of Lemma 5.5(b).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

variable {d : ℕ}

/-- An enlarged replacement cube fits in the outer cube. The larger oscillation cube
around every fine-cell centre in the inner window also fits. -/
theorem qiscaleB_window_cubes {m l : ℤ} {jd : ℕ} (hm : l + jd + 6 ≤ m)
    {w x : Vec d} (hw : w ∈ cube 0 (m - 2)) (hx : ‖w - x‖ ≤ (3 : ℝ) ^ l / 2) :
    closure (cube x (l + jd + 4)) ⊆ cube 0 m ∧
    ∀ y ∈ cube w (l - 2),
      cube x (l + jd + 4) ⊆ cube y (l + jd + 5) ∧ cube y (l + jd + 5) ⊆ cube 0 m := by
  let i : ℤ := l + jd + 4
  have hli : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ i :=
    zpow_le_zpow_right₀ (by norm_num) (by dsimp [i]; omega)
  have hlo : (3 : ℝ) ^ (l - 2) ≤ (3 : ℝ) ^ i :=
    zpow_le_zpow_right₀ (by norm_num) (by dsimp [i]; omega)
  rw [show l + (jd : ℤ) + 5 = i + 1 by dsimp [i]; omega]
  have hi : (3 : ℝ) ^ (i + 1) = 3 ^ i * 3 := zpow_add_one₀ (by norm_num) _
  have him : (3 : ℝ) ^ (i + 1) ≤ 3 ^ (m - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by dsimp [i]; omega)
  have hdepth : (3 : ℝ) ^ (m - 2) ≤ 3 ^ (m - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have htop : (3 : ℝ) ^ m = 3 ^ (m - 1) * 3 := by
    conv_lhs => rw [show m = m - 1 + 1 by omega]
    exact zpow_add_one₀ (by norm_num) _
  have hmpos : 0 < (3 : ℝ) ^ (m - 1) := zpow_pos (by norm_num) _
  rw [mem_cube_iff_norm_sub_lt, sub_zero] at hw
  have hxi : ‖x - w‖ ≤ (3 : ℝ) ^ l / 2 := by simpa only [norm_sub_rev] using hx
  refine ⟨?_, fun y hy ↦ ⟨?_, ?_⟩⟩
  · rw [Dimension.closure_cube_eq]
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_cube_iff_norm_sub_lt, sub_zero]
    have h₁ := norm_sub_le_norm_sub_add_norm_sub z x (0 : Vec d)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub x w (0 : Vec d)
    simp only [sub_zero] at h₁ h₂
    change ‖z - x‖ ≤ (3 : ℝ) ^ i / 2 at hz
    linarith only [hz, h₁, h₂, hw, hxi, hi, him, hli, hdepth, htop, hmpos]
  · intro z hz
    rw [mem_cube_iff_norm_sub_lt] at hy hz ⊢
    have h₁ := norm_sub_le_norm_sub_add_norm_sub z x y
    have h₂ := norm_sub_le_norm_sub_add_norm_sub x w y
    rw [norm_sub_rev w y] at h₂
    change ‖z - x‖ < (3 : ℝ) ^ i / 2 at hz
    linarith only [hz, hy, h₁, h₂, hxi, hi, hli, hlo]
  · intro z hz
    rw [mem_cube_iff_norm_sub_lt] at hy hz ⊢
    have h₁ := norm_sub_le_norm_sub_add_norm_sub z y (0 : Vec d)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub y w (0 : Vec d)
    simp only [sub_zero] at h₁ h₂ ⊢
    linarith only [hz, hy, h₁, h₂, hw, hi, him, hlo, hdepth, htop, hmpos]

/-- Comparison with the chain oscillation on the cube one scale larger than the
replacement cube. -/
theorem qiscaleB_osc_le [NeZero d] (M : ABKModel d) {m n i : ℤ} (x ξ : Vec d)
    (y : Fin d → ℤ) (hsub : cube x (i + 4) ⊆ cube (latticePt n y) (i + 5))
    (houter : cube (latticePt n y) (i + 5) ⊆ cube 0 m) (ω : ℤ → ShellField d) :
    cubeOscAvg M i m x ξ (hsub.trans houter) ω ≤
      ENNReal.ofReal ((3 : ℝ) ^ (1 + (d : ℝ) / 2)) *
        ENNReal.ofReal (chainOscillation M m ξ n y (i + 5) ω) := by
  unfold cubeOscAvg
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  apply ENNReal.ofReal_le_ofReal
  let U := cube (0 : Vec d) m
  let hU := cube_isDomain (0 : Vec d) m
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
  let F := TwoLevel.solutionFun U hU a ha ξ 0
  have hF : MemLp F 2 (volume.restrict U) := by
    refine (memLp_affine_sub (U := U) (U' := U) subset_rfl subset_rfl hU.2.1 ξ 0
      (solutionZeroTrace U hU a ha ξ 0).toL2 0).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U)] with z hz
    change ((0 : ScalarL2 U) : Vec d → ℝ) z = 0 at hz
    simpa [F, TwoLevel.solutionFun, vecDot] using hz
  have h := LocalStability.collar_cubeOscillation_le hsub
    (hF.mono_measure (Measure.restrict_mono_set _ houter))
  have he : (1 + (d : ℝ) / 2) * (((i + 5 : ℤ) : ℝ) - ((i + 4 : ℤ) : ℝ)) =
      1 + (d : ℝ) / 2 := by push_cast; ring
  rw [he] at h
  exact h

end QuenchedIntermittency.Moments
