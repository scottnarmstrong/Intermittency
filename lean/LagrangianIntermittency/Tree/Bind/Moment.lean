module

public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Tree.Reduction.Defs
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Cell.Cover
import IntermittentField.Inviscid.Cells.Structure
import LagrangianIntermittency.PathMoments.Quenched.Lyapunov
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Process.Markov.Restart
import LagrangianIntermittency.Tree.Reduction.Exit
import LagrangianIntermittency.Tree.Reduction.Increments
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral

/-! # Theorem 3.21(b): the moments of `Δ°_j`

`sections/13-tree.tex:83`, `e.tree.moment`. By the Markov property at `t_j` and the subinvariance on
`□_{m-2}`, `𝔼|Δ°_j|^q ≤ 3^{-nq} S^{L,*}_q(m,n;ξ)` (`lltree_lagExpect_treeInc_le`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ}

/-- Pathwise form of `e.tree.moment`: `Δ°` at time `t` vanishes unless the path is still in
`□_{m-2}` at time `t`, and then it is at most `3^{-n} 𝖬*_{τ_n}` of the shifted path. -/
private theorem lltree_abs_treeInc_le (M : ABKModel d) (m n : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 ≤ t) {q : ℝ} (hq : 0 < q)
    (w : ContinuousPath (Vec d)) :
    ENNReal.ofReal (|treeInc M m n ξ (m - 2) ω t w| ^ q) ≤
      {w | (t.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (cube 0 (m - 2)) w}.indicator
        (fun w ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) *
          pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω) (diffusiveTime M n).toNNReal
            (ContinuousPath.shift t.toNNReal w) ^ q) w := by
  have hτ := (lltree2_diffusiveTime_pos M n).le
  set V : Set (Vec d) := cube 0 (m - 2) with hV
  set u := continuousSolution M m ξ ω with hu
  set a : ℝ≥0 := t.toNNReal with ha
  set b : ℝ≥0 := (diffusiveTime M n).toNNReal with hb
  have hab : (t + diffusiveTime M n).toNNReal = a + b := Real.toNNReal_add ht hτ
  have hinc : treeInc M m n ξ (m - 2) ω t w =
      (3 : ℝ) ^ (-n) * (u (w (stoppedTime V (a + b) w)) - u (w (stoppedTime V a w))) := by
    unfold treeInc pathIncrement
    rw [hab, ← hu, ← hV, ← ha]
    ring
  by_cases halive : (a : ℝ≥0∞) < ContinuousPath.exitTime V w
  swap
  · have hle := not_lt.1 halive
    have e : stoppedTime V (a + b) w = stoppedTime V a w := by
      unfold stoppedTime
      rw [min_eq_right hle, min_eq_right (hle.trans (ENNReal.coe_le_coe.2 le_self_add))]
    rw [hinc, e, sub_self, mul_zero, abs_zero, Real.zero_rpow hq.ne', ENNReal.ofReal_zero]
    exact zero_le
  rw [Set.indicator_of_mem (show w ∈ {w : ContinuousPath (Vec d) |
    (a : ℝ≥0∞) < ContinuousPath.exitTime V w} from halive)]
  set v := ContinuousPath.shift a w with hv
  have hshift := ContinuousPath.exitTime_shift_add V w a halive
  rw [← hv] at hshift
  set s := stoppedTime V b v with hs
  have hsne : min (b : ℝ≥0∞) (ContinuousPath.exitTime V v) ≠ ⊤ :=
    ((min_le_left _ _).trans_lt ENNReal.coe_lt_top).ne
  have hsc : (s : ℝ≥0∞) = min (b : ℝ≥0∞) (ContinuousPath.exitTime V v) := by
    rw [hs]
    exact ENNReal.coe_toNNReal hsne
  have hsb : s ≤ b := by exact_mod_cast hsc.trans_le (min_le_left _ _)
  have h1 : stoppedTime V a w = a := lltree2_stoppedTime_eq halive.le
  have h2 : stoppedTime V (a + b) w = a + s := by
    have e : min ((a + b : ℝ≥0) : ℝ≥0∞) (ContinuousPath.exitTime V w) = ((a + s : ℝ≥0) : ℝ≥0∞) := by
      rw [← hshift, ENNReal.coe_add, ENNReal.coe_add,
        add_comm (ContinuousPath.exitTime V v) (a : ℝ≥0∞), min_add_add_left, hsc]
    unfold stoppedTime
    rw [e, ENNReal.toNNReal_coe]
  have h3 : stoppedTime (cube (0 : Vec d) m) s v = s := by
    refine lltree2_stoppedTime_eq ?_
    exact (hsc.trans_le (min_le_right _ _)).trans (lltree2_exitTime_le_of_subset
      (gnsplit_cube_mono (d := d) (show m - 2 ≤ m by omega)) _
      (show ContinuousPath.exitTime (cube 0 m) v ≤ ContinuousPath.exitTime (cube 0 m) v from le_rfl))
  have hdiff : u (w (stoppedTime V (a + b) w)) - u (w (stoppedTime V a w)) =
      pathIncrement (cube 0 m) u s v := by
    unfold pathIncrement
    rw [h1, h2, h3, hv, ContinuousPath.shift_apply, ContinuousPath.shift_apply, add_zero]
  have h3q : ((3 : ℝ) ^ (-n)) ^ q = (3 : ℝ) ^ (-(n : ℝ) * q) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), Int.cast_neg]
  have h30 : (0 : ℝ) ≤ 3 ^ (-n) := (zpow_pos (by norm_num) _).le
  rw [hinc, hdiff, abs_mul, abs_of_nonneg h30, Real.mul_rpow h30 (abs_nonneg _), h3q,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ hq.le) _
  exact le_iSup₂_of_le s ⟨zero_le, hsb⟩ le_rfl

/-- **`e.tree.moment`**: `𝔼|Δ°|^q ≤ 3^{-nq} S^{L,*}_q(m,n;ξ)` at every time `t ≥ 0`. -/
theorem lltree_lagExpect_treeInc_le (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m n : ℤ) (ξ : Vec d) {t : ℝ}
    (ht : 0 ≤ t) {q : ℝ} (hq : 0 < q) :
    lagExpect M hd hγ m (fun ω w ↦ ENNReal.ofReal (|treeInc M m n ξ (m - 2) ω t w| ^ q)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) * lagMaxStructureFn M hd hγ q m n ξ := by
  have : NeZero d := ⟨by omega⟩
  have hΩ : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ := by
    have h := IntermittentField.ivbridge_regEvent_properties M hM hc
    rw [← hM.1]
    exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  set c := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) with hcdef
  unfold lagExpect lagMaxStructureFn
  rw [← lintegral_const_mul' _ _ (show c ≠ ⊤ from ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [hΩ] with ω hω
  unfold quenchedLagMaxStructureFn startAverage
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  set V : Set (Vec d) := cube 0 (m - 2) with hV
  set L := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω with hL
  set F : ContinuousPath (Vec d) → ℝ≥0∞ := fun v ↦
    pathMaxIncrement (cube 0 m) (continuousSolution M m ξ ω) (diffusiveTime M n).toNNReal v ^ q
    with hF
  have hFm : Measurable F :=
    (PathMoments.ljquen_measurable_pathMaxIncrement_solution M hM hc hd hγ m n ξ ω q).1.pow_const q
  set h : Vec d → ℝ≥0∞ := fun x ↦ ∫⁻ v, F v ∂(L x).toMeasure with hh
  have hhm : Measurable h :=
    (PathMoments.ljquen_measurable_pathMaxIncrement_solution M hM hc hd hγ m n ξ ω q).2
  have hVo : IsOpen V := (cube_isDomain (0 : Vec d) (m - 2)).1
  have hQ : V = openCube 0 ((3 : ℝ) ^ (m - 2)) := IntermittentField.ivcell_cube_eq_openCube 0 _
  have hsub : ∫⁻ x in V, Process.killedLintegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω V t.toNNReal h x ≤
      ∫⁻ x in V, h x := by
    rw [hQ]
    exact (Process.ljdual_subinvariance hd hγ M m hω 0 (zpow_pos (by norm_num) _) h hhm
      t.toNNReal).1
  refine le_trans (lintegral_mono fun x ↦ ?_)
    ((lintegral_const_mul' c _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul_right hsub c))
  have halive := Process.llmarkov_measurableSet_alive (d := d) hVo t.toNNReal
  have hres := Process.llmarkov_restart hd hγ ⟨M.nu, M.nu_pos⟩ m ω hVo x t.toNNReal
    (G := fun _ ↦ c) measurable_const hFm
  refine (lintegral_mono fun w ↦ lltree_abs_treeInc_le M m n ξ ω ht hq w).trans (hres.trans_le ?_)
  unfold Process.killedLintegral
  rw [← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w ↦ ?_
  by_cases hw : w ∈ {w : ContinuousPath (Vec d) |
      (t.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime V w}
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
  · rw [Set.indicator_of_notMem hw]
    exact zero_le

end

end LagrangianIntermittency.Tree
