module

public import IntermittentField.Block.Objects.Basic
import IntermittentField.Block.Objects.Measurable
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.LocalStability.Meas.Field
import AnomalousScaling.LocalStability.Meas.Mean
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.TwoLevel.Window.Objects

/-! # Measurability of the block coarse slope

At an admissible pair of centres, the coarse slope equals AZ's comparison slope
pointwise in the shell sequence.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.LocalStability AnomalousScaling.TwoLevel

namespace IntermittentField

/-- At every pair of real centres the coarse slope is measurable in the product shell space. -/
theorem bkobj_measurable_Sig {d : ℕ} (M : ABKModel d) (m L L' : ℤ) (zz : Vec d × Vec d) :
    Measurable (bkobjSig M m L L' zz) := by
  classical
  unfold bkobjSig
  split
  · rename_i h
    obtain ⟨n, hs, i, _, heq⟩ := h.exists.choose_spec
    rw [heq]
    let := neZero_of_model M
    have h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L :=
      (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
    have h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m := by
      rw [← latticePt_zero n]
      exact (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
    have hT : Measurable (blockFresh M hs i) := by
      rw [← bkobj_eq_blockFresh M hs i]
      exact bkobj_measurable_T M m L _
    have hcoeff (s : ℤ) (a b : Fin d) : Measurable fun p : Vec d × (ℤ → ShellField d) ↦
        coeffField M.nu s p.2 p.1 a b :=
      measurable_coeffField_prod M.nu s a b fun x ↦
        (measurable_apply_entry x a b).comp (measurable_coeffField M.nu s)
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    simp only [locMeas_coarseSlope_eq M hs i h₁ h₂]
    exact measurable_compareSlope_of_prod (cube_isDomain 0 m) (cube_isDomain _ L) h₁ h₂
      (hcoeff m) (hcoeff L)
      (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
      (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
      (fun j k ↦ (measurable_pi_apply k).comp ((measurable_pi_apply j).comp hT)) a b
  · exact measurable_const

end IntermittentField
