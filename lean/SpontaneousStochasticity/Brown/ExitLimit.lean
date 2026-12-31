module

public import SpontaneousStochasticity.Brown.StoppingGeometry
public import MarkovProcess.Trajectory.ExpectedExitTime
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the time truncation

Monotone convergence bounds the full exit time by a uniform bound on the
truncated means. The terminal term then vanishes at the boundary, and
integrable exit time dominates the undiscounted occupation as well.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MarkovProcess.SubMarkovKernelSemigroup
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

variable {d : ℕ}

theorem brownian_exitTime_lintegral_le_of_truncated
    (mu : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure mu] {U : Set (Vec d)}
    (hU : IsOpen U) {C : ℝ} (hC : ∀ n : ℕ,
      (∫ p, (ContinuousPath.exitTimeTrunc U n p : ℝ) ∂mu) ≤ C) :
    (∫⁻ p, ContinuousPath.exitTime U p ∂mu) ≤ ENNReal.ofReal C := by
  have he : ContinuousPath.exitTime U = fun p : ContinuousPath (Vec d) =>
      ⨆ n : ℕ, (ContinuousPath.exitTimeTrunc U n p : ℝ≥0∞) :=
    funext fun p => (ContinuousPath.iSup_exitTimeTrunc U p).symm
  rw [he, lintegral_iSup (fun n => measurable_coe_exitTimeTrunc U hU n)
    (fun m n hmn p => ContinuousPath.monotone_exitTimeTrunc U p hmn)]
  refine iSup_le fun n => ?_
  have hS := ContinuousPath.measurable_of_isStoppingTime (ContinuousPath.exitTimeTrunc U n)
    (ContinuousPath.isStoppingTime_exitTimeTrunc U hU n)
  have hI : Integrable (fun p => (ContinuousPath.exitTimeTrunc U n p : ℝ)) mu := by
    refine Integrable.of_bound (measurable_coe_nnreal_real.comp hS).aestronglyMeasurable n
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast ContinuousPath.exitTimeTrunc_le U n p
  have hn := ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun p => (ContinuousPath.exitTimeTrunc U n p).coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal] at hn
  rw [← hn]
  exact ENNReal.ofReal_le_ofReal (hC n)

private theorem brownian_exitTimeTrunc_eq_of_le {U : Set (Vec d)} (p : ContinuousPath (Vec d))
    {n : ℕ} (hfin : ContinuousPath.exitTime U p ≠ ∞)
    (hn : (ContinuousPath.exitTime U p).toNNReal ≤ n) :
    ContinuousPath.exitTimeTrunc U n p = (ContinuousPath.exitTime U p).toNNReal := by
  apply ENNReal.coe_injective
  rw [ContinuousPath.coe_exitTimeTrunc_ennreal, ENNReal.coe_toNNReal hfin, min_eq_left]
  convert ENNReal.coe_le_coe.mpr hn using 1
  exact (ENNReal.coe_toNNReal hfin).symm

/-- Bounded observations at the truncated cube exit converge to the full
discounted occupation when the continuing payoff vanishes outside the cube. -/
theorem brownian_exitTimeTrunc_integral_tendsto
    (sigma : Set.Ioi (0 : ℝ)) {U : Set (Vec d)} (hU : IsOpen U) (x : U)
    (hExit : (∫⁻ p, ContinuousPath.exitTime U p ∂(brownianPathLaw sigma x.1).toMeasure) ≠ ∞)
    {w f : Vec d → ℝ} (hwm : Measurable w) (hfm : Measurable f)
    (hwzero : ∀ y ∉ U, w y = 0)
    {M : ℝ} (hM : 0 ≤ M) (hwM : ∀ y, ‖w y‖ ≤ M) (hfM : ∀ y, ‖f y‖ ≤ M)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let mu := (brownianPathLaw sigma x.1).toMeasure
    let τ := ContinuousPath.exitTime U
    Tendsto (fun n : ℕ => ∫ p,
      Real.exp (-lam * (ContinuousPath.exitTimeTrunc U n p : ℝ)) *
          w (p (ContinuousPath.exitTimeTrunc U n p)) +
        (∫ s in (0 : ℝ)..(ContinuousPath.exitTimeTrunc U n p : ℝ),
          Real.exp (-lam * s) * f (p (Real.toNNReal s))) ∂mu)
      atTop (𝓝 (∫ p, (∫ s in (0 : ℝ)..(τ p).toReal,
        Real.exp (-lam * s) * f (p (Real.toNNReal s))) ∂mu)) := by
  intro mu τ
  let S (n : ℕ) := ContinuousPath.exitTimeTrunc U n
  let J (n : ℕ) (p : ContinuousPath (Vec d)) :=
    Real.exp (-lam * (S n p : ℝ)) * w (p (S n p)) +
      ∫ s in (0 : ℝ)..(S n p : ℝ), Real.exp (-lam * s) * f (p (Real.toNNReal s))
  let Jlim (p : ContinuousPath (Vec d)) :=
    ∫ s in (0 : ℝ)..(τ p).toReal, Real.exp (-lam * s) * f (p (Real.toNNReal s))
  have hmτ : Measurable τ := ContinuousPath.measurable_exitTime U hU
  have hFin : ∀ᵐ p ∂mu, τ p < ∞ := ae_lt_top hmτ hExit
  have hInt : Integrable (fun p => (τ p).toReal) mu :=
    integrable_toReal_of_lintegral_ne_top hmτ.aemeasurable hExit
  change Tendsto (fun n => ∫ p, J n p ∂mu) atTop (𝓝 (∫ p, Jlim p ∂mu))
  apply tendsto_integral_of_dominated_convergence (fun p => M + (τ p).toReal * M)
  · intro n
    have hStop := ContinuousPath.isStoppingTime_exitTimeTrunc U hU (n : NNReal)
    have hSm := ContinuousPath.measurable_of_isStoppingTime (S n) hStop
    have hSe := ContinuousPath.measurable_eval_stoppingTime_borel (S n) hStop
    have hExp : Measurable (fun p => Real.exp (-lam * (S n p : ℝ))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_coe_nnreal_real.comp hSm))
    exact ((hExp.mul (hwm.comp hSe)).add
      (brownian_measurable_stopped_interval hfm lam (S n) hSm)).aestronglyMeasurable
  · exact (integrable_const _).add (hInt.mul_const _)
  · intro n
    filter_upwards [hFin] with p hp
    have hs : S n p ≤ (τ p).toNNReal := by
      rw [← ENNReal.coe_le_coe, ContinuousPath.coe_exitTimeTrunc_ennreal,
        ENNReal.coe_toNNReal hp.ne]
      exact min_le_left _ _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_mul (brownian_exp_discount_norm_le_one hlam (S n p).coe_nonneg)
        (hwM _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · exact brownian_bounded_stopped_interval hlam hM hfM p hs
  · filter_upwards [hFin, brownianPathLaw_ae_start sigma x.1] with p hp hxp
    have hp0 : p 0 ∈ U := by rw [hxp]; exact x.2
    have hFront := ContinuousPath.coordinate_exitTime_mem_frontier U hU p hp0 hp.ne
    have hnot : p (τ p).toNNReal ∉ U := by
      rw [frontier, hU.interior_eq] at hFront
      exact hFront.2
    obtain ⟨N, hN⟩ := exists_nat_ge (τ p).toNNReal
    have hEvent : (fun n => J n p) =ᶠ[atTop] fun _ => Jlim p := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have ht : S n p = (τ p).toNNReal :=
        brownian_exitTimeTrunc_eq_of_le p hp.ne (hN.trans (Nat.cast_le.mpr hn))
      simp only [J, ht, hwzero _ hnot, mul_zero, zero_add, Jlim, ENNReal.coe_toNNReal_eq_toReal]
    exact tendsto_const_nhds.congr' hEvent.symm

end SpontaneousStochasticity.Brown
