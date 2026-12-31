module

public import AnomalousScaling.Weighted.Defs.Window
public import IntermittentField.Exponents.Joining.Main.Tiling
public import QuenchedIntermittency.Frozen.Defs.Moments_windowCellAvg
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import IntermittentField.Exponents.Second.Det
import Mathlib.Analysis.MeanInequalitiesPow
import QuenchedIntermittency.Moments.Window.Spatial.Cells

/-!
# The cell moments of a window, and a concave average

Two facts for the scale inequality (`sections/12-order.tex:452-461`): the cell moment `𝒞_w(∇u[ξ])`
in a direction `e'` is at most the average of `|𝔹_Q ξ| ^ p` over the cells of the inner cube of `w`,
and `x ↦ x ^ r` with `0 < r ≤ 1` is concave.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency

/-- The mean of the powers `r ∈ (0, 1]` is at most the power of the mean. -/
theorem order_mean_rpow_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ≥0∞) {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) :
    (s.card : ℝ≥0∞)⁻¹ * ∑ z ∈ s, g z ^ r ≤ ((s.card : ℝ≥0∞)⁻¹ * ∑ z ∈ s, g z) ^ r := by
  have hc : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  have ha : ∑ _z ∈ s, (s.card : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _)]
  have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow s (fun _ ↦ (s.card : ℝ≥0∞)⁻¹)
    (fun z ↦ g z ^ r) ha ((one_le_inv₀ hr).2 hr₁)
  simp_rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one, ← Finset.mul_sum] at h
  have H := ENNReal.rpow_le_rpow h hr.le
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one] at H

/-- The cell moment of the gradient in a unit direction, for a window without rotation whose inner
cube lies in the unit cube, is at most the average of `|𝔹_Q ξ| ^ p` over the inner cells. -/
theorem order_windowCellMoment_le {d : ℕ} [NeZero d] (M : ABKModel d) {n : ℤ} {e' : Vec d}
    (he : vecNorm e' = 1) {p : ℝ} (hp : 0 ≤ p) (w : Window d) (hw : w.rot = 1)
    (hl : n + 2 ≤ w.scale) (hI : cube w.centre (w.scale - 2) ⊆ cube 0 0) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    ENNReal.ofReal (windowCellMoment n e' p w (exjGrad M ξ ω)) ≤
      windowCellAvg M n 0 p w hl hI ξ ω := by
  obtain ⟨z₀, hz₀⟩ := qiwinB2_centre_lattice w hl
  have hrot : (w.rot : Mat d) = 1 := by rw [hw]; rfl
  have hnl : n ≤ w.scale - 2 := by omega
  have hfin := finite_cellIndex_window (d := d) hnl
  unfold windowCellAvg
  refine ENNReal.ofReal_le_ofReal ?_
  rw [qiwinB2_cellAvg_eq w hz₀ (fun y ↦
    vecNorm (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) ω) ξ) ^ p), windowCellMoment,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z hz ↦ ?_) (Nat.cast_nonneg _)
  have hcell := ((cube_cellPartition hnl w.centre).2.1 z (hfin.mem_toFinset.1 hz)).trans hI
  rw [qiwinB2_latticePt_add w hz₀, hrot, compare_rotCube_one,
    show matVecMul (1 : Mat d) e' = e' from Matrix.one_mulVec e',
    extwo_cubeMatrix_eq_volumeAverage M 0 0 ω ξ hcell (Filter.EventuallyEq.refl _ _)]
  refine Real.rpow_le_rpow (abs_nonneg _) ((abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans_eq ?_) hp
  rw [he, one_mul]

end QuenchedIntermittency
