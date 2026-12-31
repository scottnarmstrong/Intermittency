module

public import IntermittentField.Block.Objects.Basic
public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Shell.Average
import AnomalousScaling.Frozen.eq_freshMatrix_iff
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.Topology.Sequences

/-! # Measurability and locality of the block matrices

The fresh and lagged matrices are measurable on shell sequences. A cube
matrix is measurable for the shells on its open parent cube.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Topology

namespace IntermittentField

variable {d : ℕ}

private theorem measurable_freshMatrix_pi (M : ABKModel d) (x : Vec d) (l : ℤ)
    (g : ℕ) (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) :
    Measurable (freshMatrix M x l g D hD) := by
  classical
  let := neZero_of_model M
  let Y (ω : ℤ → ShellField d) := (sigmaBar M (l - g))⁻¹ •
    ∑ k ∈ Finset.Ioc (l - g) l, volumeAverageMat D (Fresh.oneShellMatrix (cube_isDomain x l) (ω k))
  have hY : Measurable Y := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ by
    simpa only [Y, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Function.comp_apply] using
      (Finset.measurable_fun_sum _ fun k _ ↦
        (Fresh.measurable_average_oneShellMatrix (cube_isDomain x l)
          hD.1 hD.2.1 hD.2.2 a b).comp (measurable_pi_apply k)).const_mul _
  have hgood (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) :
      freshMatrix M x l g D hD ω = Y ω :=
    Fresh.freshMatrix_eq_sum_oneShellMatrix_of_lowerTailGood M hω x l g D hD
  by_cases hb : ∃ ω : ℤ → ShellField d, ¬ Cutoff.LowerTailGood ω
  · obtain ⟨ω₀, h₀⟩ := hb
    have hbad (ω : ℤ → ShellField d) (hω : ¬ Cutoff.LowerTailGood ω) :
        freshMatrix M x l g D hD ω = freshMatrix M x l g D hD ω₀ := by
      apply (eq_freshMatrix_iff M x l g D hD ω₀ _).2
      intro ξ
      rw [(eq_freshMatrix_iff M x l g D hD ω _).1 rfl ξ]
      have hforce := MemLp.toLp_congr (memLp_freshForcing x l g ω ξ)
        (memLp_freshForcing x l g ω₀ ξ) (Filter.Eventually.of_forall fun y ↦ by
          simp only [cutoffSum, dite_eq_right hω, dite_eq_right h₀])
      unfold freshAverage
      rw [hforce]
    have heq : freshMatrix M x l g D hD = fun ω ↦
        if Cutoff.LowerTailGood ω then Y ω else freshMatrix M x l g D hD ω₀ := by
      funext ω
      split_ifs with h
      · exact hgood ω h
      · exact hbad ω h
    rw [heq]
    exact hY.ite (Cutoff.measurableSet_lowerTailGoodSet d) measurable_const
  · have heq : freshMatrix M x l g D hD = Y :=
      funext fun ω ↦ hgood ω (not_not.mp (fun h ↦ hb ⟨ω, h⟩))
    rwa [heq]

/-- At every real centre the fresh matrix is measurable in the product shell space. -/
theorem bkobj_measurable_T (M : ABKModel d) (m L : ℤ) (z : Vec d) :
    Measurable (bkobjT M m L z) := by
  classical
  unfold bkobjT
  split
  · rename_i h
    obtain ⟨_, _, hs, i, _, heq⟩ := h.exists.choose_spec
    rw [heq]
    unfold blockFresh
    exact measurable_freshMatrix_pi M _ _ _ _ _
  · exact measurable_const

/-- At every pair of real centres the lagged factor is measurable in the product shell space. -/
theorem bkobj_measurable_P (M : ABKModel d) (m L L' : ℤ) (zz : Vec d × Vec d) :
    Measurable (bkobjP M m L L' zz) := by
  classical
  unfold bkobjP
  split
  · rename_i h
    obtain ⟨_, hs, i, _, heq⟩ := h.exists.choose_spec
    rw [heq]
    have h₁ := measurable_freshMatrix_pi M _ L (L - L').toNat _
      (subcube_subset_cube (k := L') (k' := L' - 2) (by omega) hs.2.1 i.2.2)
    have h₂ : Measurable (blockFresh M hs i) := by
      unfold blockFresh
      exact measurable_freshMatrix_pi M _ _ _ _ _
    unfold laggedFactor
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    simp only [Matrix.mul_apply, Matrix.add_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_const.add ((measurable_pi_apply k).comp ((measurable_pi_apply a).comp h₁))).mul
        (measurable_const.add ((measurable_pi_apply b).comp ((measurable_pi_apply k).comp h₂)))
  · exact measurable_const

/-- Lemma 6.1(1). The cube matrix on a measurable subset `Q` of the open parent cube
is measurable in the local shell σ-algebra of the parent. -/
theorem bkobj_measurable_cubeMatrix_sigmaLE (M : ABKModel d) [NeZero d] (s : ℤ) (x : Vec d)
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) (hQV : Q ⊆ cube x s) :
    Measurable[sigmaLE M s (cube x s)] (cubeMatrix M.nu_pos s x Q) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M s (cube x s)
  change Measurable (cubeMatrix M.nu_pos s x Q)
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_cubeAverage_of M.nu_pos s x (fun y hy a b ↦ ?_) hQ hQV _ i
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.1 hy
  exact measurable_of_tendsto_metrizable
    (fun k ↦ measurable_coeffField_entry_sigmaLE M M.nu s (hz k) a b)
    (tendsto_pi_nhds.2 fun ω ↦
      (((continuous_coeffField M.nu s ω).matrix_elem a b).tendsto y).comp hzlim)

end IntermittentField
