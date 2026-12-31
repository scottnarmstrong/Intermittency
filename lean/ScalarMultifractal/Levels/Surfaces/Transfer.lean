module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Paths
public import ScalarMultifractal.Levels.Surfaces.Geometry
public import ScalarMultifractal.Levels.Surfaces.ShellEvent
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Levels.Surfaces.PathError

/-!
# From the cutoff `l̄` to the cutoff `0` (Section 7.2)

`sections/07-levels.tex:47-49`. On `S_I`, for large `m`, a scale `l ≤ v` which is good for the cutoff `l̄` with the threshold
`ε/2` is good for the cutoff `0` with the threshold `ε`. So the count of bad scales for the cutoff `0` is at most the count
for the cutoff `l̄`, which only uses the shells of index at most `l̄`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.Surfaces

variable {d : ℕ} [NeZero d]

/-- The number `𝒳` of bad scales below `v` in excess of the density `ϑ`, for the cutoff `l` and the threshold `ε`, over the
centres in `{x : |x - z|_∞ < (2/3) 3^v}`. -/
@[expose] noncomputable def testCount (M : ABKModel d) (ε ϑ : ℝ) (v l : ℤ) (z : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  badScaleCount M.nu (sigmaBar M) ∅ 1 ω v l {x | ‖x - z‖ < 2 / 3 * (3 : ℝ) ^ v} ϑ (fun _ ↦ ε)

/-- **The transfer of the count.** For `γ ≤ γ₀` and `m` large, for every viscosity, on `S_I` the count for the cutoff `0` and
the threshold `ε` at a covering box is at most the count for the cutoff `l̄` and the threshold `ε/2`. -/
theorem exists_testCount_zero_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ᶠ m : ℕ in atTop, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (c : Vec d) (ω : ℤ → ShellField d), ω ∈ shellEvent γ c m → Cutoff.LowerTailGood ω →
      ∀ j ≤ m, ∀ z ∈ coveringBoxes c m j, ∀ ϑ : ℝ,
        testCount M ε ϑ (boxScale d m) 0 (latticePt (boxScale d m) z) ω ≤
          testCount M (ε / 2) ϑ (boxScale d m) (testCutoff d m) (latticePt (boxScale d m) z) ω := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_pathError_zero_le d hd hc
  refine ⟨γ₀, hγ₀, ?_⟩
  filter_upwards [H ε hε hε'] with m H γ M hM hγ c ω hω hgood j hj z hz ϑ
  obtain ⟨rfl, hcs, -⟩ := hM
  have hd1 : 1 ≤ d := by omega
  have hsub (x : Vec d) (hx : ‖x - latticePt (boxScale d m) z‖ < 2 / 3 * (3 : ℝ) ^ boxScale d m) :
      cube x (testCutoff d m + 2) ⊆ cube c (4 - (m : ℤ)) := by
    rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball]
    refine Metric.ball_subset_ball' ?_
    have h1 := (abs_le.1 (norm_sub_le_of_mem_coveringBoxes hz)).2
    have h2 := surfaceRadius_le hj
    have h3 := zpow_boxScale_le_cell hd1 m
    have h4 : (3 : ℝ) ^ (testCutoff d m + 2) ≤ (3 : ℝ) ^ (-(m : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (testCutoff_add_two_le hd1 m)
    have h5 := norm_sub_le_norm_sub_add_norm_sub x (latticePt (boxScale d m) z) c
    have h6 : (3 : ℝ) ^ (4 : ℤ) = 81 := by norm_num
    have h7 : (0 : ℝ) < (3 : ℝ) ^ (-(m : ℤ)) := by positivity
    rw [dist_eq_norm, show (4 : ℤ) - m = -(m : ℤ) + 4 by ring, zpow_add₀ (by norm_num) (-(m : ℤ)), h6]
    linarith
  unfold testCount badScaleCount
  refine iSup_mono fun l₀ ↦ iSup_mono fun hl₀ ↦ iSup_mono fun w ↦ iSup_mono fun hw ↦ ENNReal.ofReal_le_ofReal ?_
  refine sub_le_sub_right ?_ _
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, not_le.1 fun h ↦ not_le.2 hi.2 (H M hcs hγ c ω hω hgood _ (hsub _ hw) i (Finset.mem_Icc.1 hi.1).2 h)⟩

end ScalarMultifractal.Levels.Surfaces
