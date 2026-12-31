module

public import AnomalousScaling.Weighted.Defs.Observables
public import ScalarMultifractal.One.Diff.Moments.Energy
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Exponents.Second.Det
import QuenchedIntermittency.Moments.Window.Spatial.Cell
import QuenchedIntermittency.Moments.Window.Spatial.Det
import ScalarMultifractal.Cells.Family

/-! # The cell averages on the windows which tile `3U` (Section 14.2, Step 2e)

Source: `sections/14b-one.tex:306-321`. For `U = 3^L z + □_L` the inner cubes of the windows of scale
`L + 2 - g` and centres in `3^{L-g} ℤ^d ∩ 3U` tile `3U`. On a window `w` the mean of `|(∇u)_{Q'}|³` over the
cells of the inner cube is at most `C Z_w³ (σ̄_0 μ(W_w)/(σ̄_w |W_w|))^{3/2} (∑_b S^♭_{w,e_b})^{3/4}`, with the
maximal observables of order `4`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open IntermittentField QuenchedIntermittency.Moments
open ScalarMultifractal.Levels.Parent
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ}

/-- The variable `Z` of the single cube `c + □_k`, with the top `0`. -/
@[expose] noncomputable def cubeError [NeZero d] (M : ABKModel d) (k : ℤ) (c : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (qiresampleZ M k 0 (N := 0) (fun _ ↦ c) ω)

/-- The window of scale `L + 2 - g` whose inner cube is the cell `3^L z + 3^{L-g} v + □_{L-g}`. -/
@[expose] noncomputable def gridWindow (z : Fin d → ℤ) (L : ℤ) (g : ℕ) (v : Fin d → ℤ) : Window d where
  rot := 1
  centre := latticePt L z + latticePt (L - g) v
  scale := L + 2 - g
  centre_mem := ⟨(fun i ↦ (3 : ℤ) ^ (L - (L - (g : ℤ))).toNat * z i) + v, by
    rw [Cells.latticePt_add_latticePt (by omega : L - (g : ℤ) ≤ L),
      show L + 2 - (g : ℤ) - 2 = L - g by ring]
    rfl⟩

/-- The windows of `gridWindow` for the cells of `3U` lie in `3^L z + □_{L+2}`. -/
theorem gridWindow_subset (z : Fin d → ℤ) (L : ℤ) {g : ℕ} (hg : 1 ≤ g) {v : Fin d → ℤ}
    (hv : v ∈ cellIndex d (L - g) (L + 1)) :
    ‖(gridWindow z L g v).centre - latticePt L z‖ < (3 : ℝ) ^ (L + 1) / 2 ∧
      cube (gridWindow z L g v).centre (gridWindow z L g v).scale ⊆ cube (latticePt L z) (L + 2) := by
  have h2 : ‖latticePt L z + latticePt (L - g) v - latticePt L z‖ < (3 : ℝ) ^ (L + 1) / 2 :=
    mem_cube_iff_norm_sub_lt.1 (TwoLevel.two_window_grid_centre_mem_iff (z := latticePt L z).2 hv)
  refine ⟨h2, fun x hx ↦ ?_⟩
  have h1 : ‖x - (latticePt L z + latticePt (L - g) v)‖ < (3 : ℝ) ^ (L + 2 - (g : ℤ)) / 2 :=
    mem_cube_iff_norm_sub_lt.1 hx
  rw [mem_cube_iff_norm_sub_lt]
  have h3 : (3 : ℝ) ^ (L + 2 - (g : ℤ)) ≤ (3 : ℝ) ^ (L + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h4 : ‖x - latticePt L z‖ ≤ ‖x - (latticePt L z + latticePt (L - g) v)‖ +
      ‖latticePt L z + latticePt (L - g) v - latticePt L z‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [sub_add_sub_cancel]
  have h5 : (0 : ℝ) < (3 : ℝ) ^ (L + 1) := zpow_pos (by norm_num) _
  have h6 : (3 : ℝ) ^ (L + 2) = 3 * (3 : ℝ) ^ (L + 1) := by
    rw [show L + 2 = L + 1 + 1 by ring, zpow_add_one₀ (by norm_num), mul_comm]
  rw [h6]
  linarith

variable [NeZero d]

omit [NeZero d] in
/-- The mean of the cubes over the cells by the mean of the fourth powers. -/
private theorem gridMean_three_le (c : Vec d) {n k : ℤ} (h : n ≤ k) (f : Set (Vec d) → ℝ≥0∞) :
    gridSum c k n (fun Q ↦ f Q ^ (3 : ℝ)) / 3 ^ (d * (k - n).toNat) ≤
      (gridSum c k n (fun Q ↦ f Q ^ (4 : ℝ)) / 3 ^ (d * (k - n).toNat)) ^ (3 / 4 : ℝ) := by
  set T := (finite_cellIndex d n k).toFinset with hT
  have hc : (T.card : ℝ≥0∞) = 3 ^ (d * (k - n).toNat) := by
    rw [hT, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d n k), TwoLevel.ncard_cellIndex_eq_pow h]
    norm_num
  have hc0 : (T.card : ℝ≥0∞) ≠ 0 := by rw [hc]; positivity
  have h1 := ENNReal.rpow_arith_mean_le_arith_mean_rpow T (fun _ ↦ (T.card : ℝ≥0∞)⁻¹)
    (fun y ↦ f (cube (c + latticePt n y) n) ^ (3 : ℝ))
    (by rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _)])
    (p := 4 / 3) (by norm_num)
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul, hc] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [← ENNReal.rpow_mul, show (4 / 3 * (3 / 4) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2
  refine h2.trans (le_of_eq ?_)
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← ENNReal.rpow_mul]
  norm_num

/-- **The cell average of one window** at the order `3`, by the maximal observables of order `4`. -/
theorem exists_window_mean_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) (Cδ : ℝ) (w : Window d) (n : ℤ),
      w.rot = 1 → n + 2 ≤ w.scale → w.scale ≤ 0 → cube w.centre w.scale ⊆ cube 0 0 →
      gridSum w.centre (w.scale - 2) n
          (fun Q ↦ ENNReal.ofReal (vecNorm (volumeAverageVec Q (viscousGrad M ω ξ))) ^ (3 : ℝ)) /
          3 ^ (d * (w.scale - 2 - n).toNat) ≤
        ENNReal.ofReal C * (cubeError M w.scale w.centre ω ^ (3 : ℝ) *
          (∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) 4 0 w ω) ^ (3 / 4 : ℝ)) *
          (ENNReal.ofReal (sigmaBar M 0 / sigmaBar M w.scale) *
            (slopeViscousMeasure M ω ξ (cube w.centre w.scale) / volume (cube w.centre w.scale))) ^
              (3 / 2 : ℝ) := by
  obtain ⟨C, hC, H⟩ := exists_oscillation_sq_le d
  refine ⟨(d : ℝ) ^ (3 : ℝ) * C ^ (3 / 2 : ℝ), ?_, fun M ω ξ Cδ w n hw hn h0 hsub ↦ ?_⟩
  · have : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨u, hu, hg⟩ := exists_viscousSolution M ω ξ
  have hcar : w.carrier = cube w.centre w.scale := exmax_carrier_of_rot_one hw
  have h1 := qiwinB2_cell_le M Cδ (n := n) (m := 0) (p := 4) (by norm_num) w hw hn h0 (hcar ▸ hsub) ω ξ u hu hg
  obtain ⟨z₀, hz₀⟩ := qiwinB2_centre_lattice w hn
  have hle : n ≤ w.scale - 2 := by omega
  -- the cell average is the mean over the grid
  have h2 : gridSum w.centre (w.scale - 2) n
      (fun Q ↦ ENNReal.ofReal (vecNorm (volumeAverageVec Q (viscousGrad M ω ξ))) ^ (4 : ℝ)) /
        3 ^ (d * (w.scale - 2 - n).toNat) =
      ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube w.centre (w.scale - 2)} fun z ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n z) n) ω) ξ) ^ (4 : ℝ)) := by
    rw [qiwinB2_cellAvg_eq w hz₀ fun z ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n z) n) ω) ξ) ^ (4 : ℝ),
      finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex d n (w.scale - 2)),
      TwoLevel.ncard_cellIndex_eq_pow hle, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _, gridSum]
    congr 1
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hs := ((cube_cellPartition hle w.centre).2.1 y ((Set.Finite.mem_toFinset _).1 hy)).trans
        ((TwoLevel.chainA_cube_subset w.centre (by omega : w.scale - 2 ≤ w.scale)).trans hsub)
      rw [qiwinB2_latticePt_add w hz₀, extwo_cubeMatrix_eq_volumeAverage M 0 0 ω ξ hs
        (g := viscousGrad M ω ξ) Filter.EventuallyEq.rfl,
        ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) (by norm_num)]
      rfl
    · rw [Nat.cast_pow, ENNReal.ofReal_pow (by positivity)]
      norm_num
  refine (gridMean_three_le w.centre hle _).trans ?_
  rw [h2]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
  have h3 := ENNReal.rpow_le_rpow (H M ω ξ w.centre w.scale hsub u hu hg) (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hZ0 : 0 ≤ qiresampleZ M w.scale 0 (N := 0) (fun _ ↦ w.centre) ω :=
    zero_le_one.trans (qiresampleZ_one_le M _ _ _ ω)
  have hσ : 0 ≤ sigmaBar M 0 / sigmaBar M w.scale :=
    div_nonneg (Annealed.sigmaBar M 0).2.le (Annealed.sigmaBar M w.scale).2.le
  have h4 : ENNReal.ofReal (cubeOscillation (cube w.centre w.scale) w.scale u.toFun) ^ (3 : ℝ) ≤
      ENNReal.ofReal (C ^ (3 / 2 : ℝ)) * cubeError M w.scale w.centre ω ^ (3 : ℝ) *
        (ENNReal.ofReal (sigmaBar M 0 / sigmaBar M w.scale) *
          (slopeViscousMeasure M ω ξ (cube w.centre w.scale) / volume (cube w.centre w.scale))) ^
            (3 / 2 : ℝ) := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 * (3 / 2) : ℝ) = 3 by norm_num] at h3
    refine h3.trans (le_of_eq ?_)
    rw [show C * (sigmaBar M 0 / sigmaBar M w.scale) *
        qiresampleZ M w.scale 0 (N := 0) (fun _ ↦ w.centre) ω ^ 2 =
        C * qiresampleZ M w.scale 0 (N := 0) (fun _ ↦ w.centre) ω ^ 2 *
          (sigmaBar M 0 / sigmaBar M w.scale) by ring, ENNReal.ofReal_mul (by positivity), mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_mul hC.le,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num),
      ENNReal.ofReal_pow hZ0, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 * (3 / 2) : ℝ) = 3 by norm_num, cubeError]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, show (4 * (3 / 4) : ℝ) = 3 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hd0,
    show (4 * (3 / 4) : ℝ) = 3 by norm_num, ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' (mul_le_mul' le_rfl h4) le_rfl).trans (le_of_eq ?_)
  ring

end ScalarMultifractal.One.Diff.Moments
