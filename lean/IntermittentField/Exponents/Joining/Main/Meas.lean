module

public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Model.Core.Facts

/-!
# Joining, Step 2: measurability of the cell moment of a window (08:226)

`ω ↦ 𝒞_w(∇u^ν_0[ξ](ω))` is measurable for a window of rotation `I` in `□_0` (`exjmain_measurable_wcm`): a finite sum of
powers of cell averages of the gradient (`measurable_volumeAverageVec_solutionGrad`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} [NeZero d]

theorem exjmain_measurable_avg (M : ABKModel d) (ξ : Vec d) {S : Set (Vec d)} (hS : MeasurableSet S)
    (hSU : S ⊆ cube 0 0) (i : Fin d) :
    Measurable fun ω : ℤ → ShellField d ↦ volumeAverageVec S (solutionGrad (cube 0 0) (cube_isDomain 0 0)
      (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) i :=
  measurable_volumeAverageVec_solutionGrad (A := fun ω ↦ coeffField M.nu 0 ω) M.nu_pos (cube_isDomain 0 0)
    (fun ω i j ↦ (continuous_coeffField M.nu 0 ω).matrix_elem i j) (fun ω ↦ coeffField_add_swap M.nu 0 ω)
    (fun x _ a b ↦ (measurable_apply_entry x a b).comp (measurable_coeffField M.nu 0))
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0 hS hSU i

theorem exjmain_measurable_wcm (M : ABKModel d) {n : ℤ} {w : Window d} (hw : w.rot = 1)
    (hn : n + 2 ≤ w.scale) (hsub : w.carrier ⊆ cube 0 0) (e' ξ : Vec d) (p : ℝ) :
    Measurable fun ω : ℤ → ShellField d ↦ windowCellMoment n e' p w (solutionGrad (cube 0 0)
      (cube_isDomain 0 0) (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) := by
  have hrot : (w.rot : Mat d) = 1 := by rw [hw]; rfl
  have hfin := finite_cellIndex_window (d := d) (show n ≤ w.scale - 2 by omega)
  unfold windowCellMoment
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Measurable.div_const (Finset.measurable_sum _ fun z hz ↦ ?_) _
  have hcell := (cell_subset_carrier hn (hfin.mem_toFinset.1 hz)).trans hsub
  rw [hrot, compare_rotCube_one] at hcell ⊢
  have hav : ∀ i, Measurable fun ω : ℤ → ShellField d ↦ volumeAverageVec
      (cube (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) (solutionGrad (cube 0 0) (cube_isDomain 0 0)
        (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) i :=
    fun i ↦ exjmain_measurable_avg M ξ (measurableSet_cube _ _) hcell i
  refine Measurable.pow_const (continuous_abs.measurable.comp ?_) _
  unfold vecDot
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hav i)

end IntermittentField
