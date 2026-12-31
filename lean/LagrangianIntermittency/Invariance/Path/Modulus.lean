module

public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
import LagrangianIntermittency.Invariance.Fixed.Cells
import LagrangianIntermittency.Process.Markov.Killed
import LagrangianIntermittency.Process.Markov.Restart
import LagrangianIntermittency.Process.Martingale.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import SpontaneousStochasticity.Brown.StoppingGeometry

/-! # The oscillation of the diffusion on the steps of a mesh

`sections/10-clt.tex:106`. If from every starting point of `U` the diffusion leaves a cube `z + □_k`
around it before time `h` with probability at most `e`, then the probability that on one of the `N`
steps of length `h` it moves by more than `√d 3^k` is at most `P[T(U) ≤ S] + N e`, `N h ≤ S` (Markov
property at the times `j h`). -/

public section

open MeasureTheory Homogenization MarkovProcess SpontaneousStochasticity AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- **The oscillation of the diffusion on a mesh** (`10:106`). -/
theorem llclt3_oscillation_le (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ)
    {U : Set (Vec d)} (hU : IsOpen U) (x : Vec d) {h S : ℝ≥0} {N : ℕ} (hN : (N : ℝ≥0) * h ≤ S)
    {k : ℤ} {ϑ e : ℝ} (he : 0 ≤ e) (hϑ : 0 ≤ ϑ)
    (hexit : (cutoffDiffusion hd hγ ν m ω x).toMeasure
      {w | ContinuousPath.exitTime U w ≤ (S : ℝ≥0∞)} ≤ ENNReal.ofReal ϑ)
    (hcell : ∀ y ∈ U, ∃ z : Vec d, y ∈ closure (cube z (k - 1)) ∧
      (cutoffDiffusion hd hγ ν m ω y).toMeasure
        {v | ContinuousPath.exitTime (cube z k) v ≤ (h : ℝ≥0∞)} ≤ ENNReal.ofReal e) :
    (cutoffDiffusion hd hγ ν m ω x).toMeasure
        {w | ∃ j < N, ∃ r ≤ h,
          Real.sqrt d * 3 ^ k < Book.Ch02.vecNorm (w ((j : ℝ≥0) * h + r) - w ((j : ℝ≥0) * h))} ≤
      ENNReal.ofReal (ϑ + N * e) := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  set P : Vec d → Measure (ContinuousPath (Vec d)) := fun y ↦
    (cutoffDiffusion hd hγ ν m ω y).toMeasure with hP
  set ρ : ℝ := Real.sqrt d * 3 ^ k with hρ
  set F : Set (ContinuousPath (Vec d)) := {v | ∃ r ≤ h, ρ < Book.Ch02.vecNorm (v r - v 0)} with hF
  have hFm : MeasurableSet F := by
    have e : F = ⋃ r ∈ Set.Iic h, {v | ρ < Book.Ch02.vecNorm (v r - v 0)} := by
      ext v; simp [hF]
    rw [e]
    refine (isOpen_biUnion fun r _ ↦ isOpen_lt continuous_const ?_).measurableSet
    exact (continuous_norm.comp (PiLp.continuous_toLp 2 _)).comp
      ((continuous_eval_const (F := ContinuousPath (Vec d)) r).sub (continuous_eval_const 0))
  have hFP (y : Vec d) (hy : y ∈ U) : P y F ≤ ENNReal.ofReal e := by
    obtain ⟨z, hz, hzP⟩ := hcell y hy
    refine le_trans (measure_mono_ae ?_) hzP
    filter_upwards [Process.ljmartA_ae_start hd hγ ν m hω y] with v hv hvF
    obtain ⟨r, hr, hlt⟩ := hvF
    by_contra hc
    have hmem : v r ∈ cube z k := ContinuousPath.mem_of_lt_exitTime _ v r
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) (not_le.1 hc))
    rw [hv] at hlt
    exact absurd hlt (not_lt.2 (llclt2_vecNorm_sub_le hz hmem))
  set E : ℕ → Set (ContinuousPath (Vec d)) := fun j ↦
    {w | (((j : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime U w} ∩
      ContinuousPath.shift ((j : ℝ≥0) * h) ⁻¹' F with hE
  have hEP (j : ℕ) : P x (E j) ≤ ENNReal.ofReal e := by
    set t : ℝ≥0 := (j : ℝ≥0) * h with ht
    set A : Set (ContinuousPath (Vec d)) := {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
    have hAm : MeasurableSet A := Process.llmarkov_measurableSet_alive hU t
    have hsh := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
    have hres := Process.llmarkov_restart hd hγ ν m ω hU x t (G := fun _ ↦ 1) measurable_const
      (F := F.indicator 1) (measurable_const.indicator hFm)
    simp only [one_mul] at hres
    have hl : P x (E j) = ∫⁻ w, A.indicator
        (fun w ↦ F.indicator 1 (ContinuousPath.shift t w)) w ∂(P x) := by
      rw [hE, ← lintegral_indicator_one (hAm.inter (hsh hFm))]
      refine lintegral_congr fun w ↦ ?_
      by_cases h1 : w ∈ A <;> by_cases h2 : ContinuousPath.shift t w ∈ F <;>
        simp [Set.indicator, A, h2] at h1 ⊢
    rw [hl, hres]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal e) fun w ↦ ?_).trans (by simp)
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw, lintegral_indicator_one hFm]
      exact hFP _ (ContinuousPath.mem_of_lt_exitTime _ w t hw)
    · rw [Set.indicator_of_notMem hw]
      exact zero_le
  have hsub : {w : ContinuousPath (Vec d) | ∃ j < N, ∃ r ≤ h,
        ρ < Book.Ch02.vecNorm (w ((j : ℝ≥0) * h + r) - w ((j : ℝ≥0) * h))} ⊆
      {w | ContinuousPath.exitTime U w ≤ (S : ℝ≥0∞)} ∪ ⋃ j ∈ Finset.range N, E j := by
    rintro w ⟨j, hj, r, hr, hlt⟩
    by_cases hw : (((j : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime U w
    · refine Or.inr (Set.mem_biUnion (Finset.mem_range.2 hj) ⟨hw, r, hr, ?_⟩)
      change ρ < Book.Ch02.vecNorm (w ((j : ℝ≥0) * h + r) - w ((j : ℝ≥0) * h + 0))
      rwa [add_zero]
    · refine Or.inl ((not_lt.1 hw).trans (ENNReal.coe_le_coe.2 (le_trans ?_ hN)))
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj.le) zero_le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add hϑ (mul_nonneg (Nat.cast_nonneg _) he),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine add_le_add hexit ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ hEP j).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul]

end LagrangianIntermittency.Invariance
