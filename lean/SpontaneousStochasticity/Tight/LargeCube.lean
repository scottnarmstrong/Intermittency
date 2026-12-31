module

public import SpontaneousStochasticity.Interfaces.Tight
import SpontaneousStochasticity.Classical.CubeGeometry
import MarkovProcess.Path.Exhaustion

/-! # The initial containing cube and its small-viscosity cutoff -/

public section

namespace SpontaneousStochasticity.Tight

open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Tight
open scoped ENNReal NNReal Topology

/-- The triadic side lengths tend to infinity as the integer index grows. -/
theorem tight_triadic_side_tendsto_atTop :
    Tendsto (fun m : ℤ => (3 : ℝ) ^ m) atTop atTop := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_intCast_atTop_atTop (R := ℝ)).atTop_mul_const hlog)
  convert ht using 1
  funext m
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact congrArg Real.exp (mul_comm (Real.log 3) (m : ℝ))

/-- The first cube is chosen before its viscosity cutoff. At viscosities
below that cutoff the estimate persists in every larger centered cube. -/
theorem tight_large_cube_choice {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {c : ℝ} (hc : 0 < c)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d)) (cc : Set (ShellSequence d))
    (hA : ∀ m : ℤ, (d : ℤ) + 3 ≤ m → isSmallViscosityExitEvent hd hg P c m 0 0 (A m 0 0))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaTight cc A)
    (K : Set (Vec d)) (hK : IsCompact K) (T : ℝ≥0) (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℤ, (d : ℤ) + 3 ≤ m₀ ∧ K ⊆ openCube 0 ((3 : ℝ) ^ (m₀ - 1)) ∧
      j.1 ∈ A m₀ 0 0 ∧ Real.exp (tightnessDiscount gamma 0 * (T : ℝ) - c * (3 : ℝ) ^ m₀) < ε ∧
      ∃ nu₀ : ℝ, 0 < nu₀ ∧ nu₀ ≤ 1 ∧
        ∀ (M : ℤ), m₀ ≤ M → ∀ (negative : Bool) (x : Vec d), x ∈ K →
          ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ nu₀ →
            let sample := if negative then Gauge.negateOmegaReg j else j
            (Viscous.livePathLawFor hd hg sample nu x).toMeasure
              {w | ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ M)) w ≤ (T : ℝ≥0∞)} ≤
                ENNReal.ofReal (Real.exp (tightnessDiscount gamma 0 * (T : ℝ) - c * (3 : ℝ) ^ m₀)) := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hshift : Tendsto (fun m : ℤ => m - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-1 : ℤ) tendsto_id
  have hlarge : ∀ᶠ m : ℤ in atTop, 2 * B < (3 : ℝ) ^ (m - 1) :=
    (tight_triadic_side_tendsto_atTop.comp hshift).eventually_gt_atTop (2 * B)
  have hsmall : Tendsto
      (fun m : ℤ => Real.exp (tightnessDiscount gamma 0 * (T : ℝ) - c * (3 : ℝ) ^ m))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tight_triadic_side_tendsto_atTop.const_mul_atTop hc)).const_mul
        (Real.exp (tightnessDiscount gamma 0 * (T : ℝ)))
    simpa only [Real.exp_sub, Function.comp_def, Real.exp_neg, div_eq_mul_inv, mul_zero] using h
  have hevent : ∀ᶠ m : ℤ in atTop, (d : ℤ) + 3 ≤ m ∧ j.1 ∈ A m 0 0 := hj.1.2
  obtain ⟨m₀, ⟨hm₀, hjm⟩, hsize, hexp⟩ :=
    (hevent.and (hlarge.and (hsmall.eventually_lt_const hε))).exists
  have hKsub : K ⊆ openCube 0 ((3 : ℝ) ^ (m₀ - 1)) := by
    intro x hx
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity),
      Metric.mem_ball, dist_zero_right]
    linarith only [hB x hx, hsize]
  obtain ⟨_, _, hreg, h⟩ := hA m₀ hm₀
  obtain ⟨nu₀, hnu₀, hnu₀cap, hearly⟩ := (h ⟨j.1, hjm⟩).1
  refine ⟨m₀, hm₀, hKsub, hjm, hexp, nu₀, hnu₀, ?_, ?_⟩
  · simpa only [Int.cast_zero, mul_zero, Real.rpow_zero] using hnu₀cap
  · intro M hM negative x hx nu hnu sample
    have hsub : openCube (0 : Vec d) ((3 : ℝ) ^ m₀) ⊆ openCube 0 ((3 : ℝ) ^ M) := by
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity),
        SpontaneousStochasticity.Classical.openCube_eq_supBall _ (by positivity)]
      exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num) hM) (by norm_num))
    have hprob := hearly negative x (subset_closure (hKsub hx)) nu hnu T hT
    have hmono : {w | ContinuousPath.exitTime (openCube (0 : Vec d) ((3 : ℝ) ^ M)) w ≤ (T : ℝ≥0∞)}
        ⊆ {w | ContinuousPath.exitTime (openCube (0 : Vec d) ((3 : ℝ) ^ m₀)) w ≤ (T : ℝ≥0∞)} :=
      fun w hw => (ContinuousPath.exitTime_mono hsub w).trans hw
    exact (measure_mono hmono).trans (by simpa only [sub_zero] using hprob)

end SpontaneousStochasticity.Tight
