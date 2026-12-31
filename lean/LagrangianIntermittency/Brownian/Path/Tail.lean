module

public import SpontaneousStochasticity.Gauss.BrownianExit
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LagrangianIntermittency.Brownian.Path.Law

/-! # Brownian path tails and the killed/free comparison

*Lagrangian intermittency*, `sections/10-clt.tex:92-96`, `sections/11-law.tex:67` and
`sections/12-decay.tex:78`: the tail of `sup_{s ≤ t} |W_s|` and of the exit time of a Brownian
motion from a set containing a ball around its starting point (from the exit estimate of
SpontaneousStochasticity for centered cubes), and the error made by killing at an exit time. -/

public section

open MeasureTheory Homogenization MarkovProcess SpontaneousStochasticity
  SpontaneousStochasticity.Brown
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Brownian

variable {d : ℕ}

/-- **Exit tail.** A Brownian path of diffusivity `σ` from `x` leaves an open set containing the
  open
sup-norm ball of radius `a` around `x` before time `t` with probability at most
`2d exp(-a²/(4σt))`. -/
theorem llbm_exit_tail (sigma : Set.Ioi (0 : ℝ)) {x : Vec d} {a : ℝ} (ha : 0 < a) {t : ℝ≥0}
    (ht : 0 < t) {U : Set (Vec d)} (hUo : IsOpen U) (hU : ∀ y, ‖y - x‖ < a → y ∈ U) :
    (brownianPathLaw sigma x).toMeasure {w | ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)} ≤
      (2 * d : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a ^ 2 / (4 * sigma.1 * (t : ℝ))))) := by
  let T (w : ContinuousPath (Vec d)) : ContinuousPath (Vec d) :=
    ⟨fun s => x + w s, by fun_prop⟩
  have hTm : Measurable T :=
    ContinuousMap.measurable_iff_eval.2 fun s => (ContinuousMap.measurable_eval s).const_add x
  have hlaw := llbm_scaling sigma sigma 0 x 1 1 (by simp) (T := T)
    (fun w s => by simp only [T, ContinuousMap.coe_mk, one_smul, one_mul])
  rw [smul_zero, add_zero] at hlaw
  rw [← hlaw]
  have hsub : T ⁻¹' {w | ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)} ⊆
      {w | ContinuousPath.exitTime (openCube (0 : Vec d) (2 * a)) w ≤ (t : ℝ≥0∞)} := by
    intro w hw
    refine le_trans (le_sInf ?_) (show ContinuousPath.exitTime U (T w) ≤ (t : ℝ≥0∞) from hw)
    rintro _ ⟨v, rfl, hv⟩
    refine ContinuousPath.exitTime_le_of_notMem _ _ _ fun hmem => hv (hU _ ?_)
    change ‖x + w v - x‖ < a
    rw [add_sub_cancel_left, pi_norm_lt_iff ha]
    intro i
    have hi := Set.mem_univ_pi.1 hmem i
    simp only [Pi.zero_apply, Set.mem_Ioo] at hi
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  have hm : MeasurableSet {w : ContinuousPath (Vec d) |
      ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)} := by
    simp_rw [ContinuousPath.exitTime_le_iff_mem_hitsSetBy U hUo]
    exact (ContinuousPath.canonicalFiltration (alpha := Vec d)).le t _
      (ContinuousPath.measurableSet_hitsSetBy t _ hUo.isClosed_compl)
  rw [Measure.map_apply hTm hm]
  refine (measure_mono hsub).trans
    ((Gauss.gaussian_brownian_exit_tail d sigma (r := 2 * a) (by positivity) ht).trans_eq ?_)
  congr 3
  ring

/-- **Sup tail** of a centered Brownian path. -/
theorem llbm_sup_tail (sigma : Set.Ioi (0 : ℝ)) {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    (brownianPathLaw sigma (0 : Vec d)).toMeasure
      {w | ∃ s ≤ t, a ≤ ⨆ i, |w s i|} ≤
      (2 * d : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a ^ 2 / (4 * sigma.1 * (t : ℝ))))) := by
  refine (measure_mono ?_).trans (llbm_exit_tail sigma (x := 0) ha ht
    (U := Metric.ball 0 a) Metric.isOpen_ball fun y hy => by simpa using hy)
  rintro w ⟨s, hs, has⟩
  have hn : a ≤ ‖w s‖ := has.trans (Real.iSup_le (fun i => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (w s) i) (norm_nonneg _))
  refine (ContinuousPath.exitTime_le_of_notMem _ _ s fun h => ?_).trans (ENNReal.coe_le_coe.2 hs)
  rw [mem_ball_zero_iff] at h
  exact not_lt.2 hn h

/-- **Killed versus free.** Dropping the paths which have left `U` before time `t` changes the
expectation of `f (w t)`, `|f| ≤ M`, by at most `2 M` times the exit probability. -/
theorem llbm_killed_vs_free (sigma : Set.Ioi (0 : ℝ)) (x : Vec d) {U : Set (Vec d)}
    (hU : IsOpen U) (t : ℝ≥0) {f : Vec d → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) :
    |(∫ w, {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
          (fun w => f (w t)) w ∂(brownianPathLaw sigma x).toMeasure) -
        ∫ w, f (w t) ∂(brownianPathLaw sigma x).toMeasure| ≤
      2 * M * (brownianPathLaw sigma x).toMeasure.real
        {w | ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)} := by
  set μ := (brownianPathLaw sigma x).toMeasure with hμ
  set E : Set (ContinuousPath (Vec d)) := {w | ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)} with hE
  have hEm : MeasurableSet E := by
    simp_rw [hE, ContinuousPath.exitTime_le_iff_mem_hitsSetBy U hU]
    exact (ContinuousPath.canonicalFiltration (alpha := Vec d)).le t _
      (ContinuousPath.measurableSet_hitsSetBy t _ hU.isClosed_compl)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hfm : Measurable (fun w : ContinuousPath (Vec d) => f (w t)) :=
    hf.comp (ContinuousMap.measurable_eval t)
  have hint : Integrable (fun w => f (w t)) μ :=
    Integrable.of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun w => hM (w t))
  have hset : {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U w} = Eᶜ := by
    ext w
    simp [hE]
  rw [hset, integral_indicator hEm.compl, abs_sub_comm, ← integral_add_compl hEm hint,
    add_sub_cancel_right]
  have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := E) (f := fun w => f (w t))
    (C := M) (measure_lt_top _ _) fun w _ => hM (w t)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  linarith only [hM0]

end LagrangianIntermittency.Brownian
