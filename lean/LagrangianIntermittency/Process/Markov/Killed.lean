module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import AnomalousScaling.Frozen.Defs.IsShellModel
import LagrangianIntermittency.Process.Markov.Restart
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Paths.Measurable.Kernel
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The killed semigroup of the cutoff diffusion (nonnegative observables)

`sections/10-invariance.tex:25, :81`, `11:51`, `13:55`, Proposition 4.4(a) and (c): the killed
operators `P^U_t φ(x) = 𝔼^x_ω[φ(X_t) 1_{t<T(U)}]` on `[0,∞]`-valued Borel `φ`, their semigroup
property (from the restart identity `llmarkov_restart` and `exitTime_shift_add`), measurability (in
`x`, and jointly with the sample), and the `L²` contraction on axis cubes (from the subinvariance
`ljdual_subinvariance`, which is the `L¹` statement `∫_U P^U_t φ ≤ ∫_U φ`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- The killed operator `P^U_t φ (x) = 𝔼^x_ω[φ(X_t) 1_{t<T(U)}]` of the cutoff diffusion, for a
`[0,∞]`-valued observable. -/
@[expose] noncomputable def killedLintegral (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) (U : Set (Vec d)) (t : ℝ≥0)
    (φ : Vec d → ℝ≥0∞) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ φ (w t)) w
    ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure

variable (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v}) (m : ℤ)
  (ω : ℤ → ShellField d) {U : Set (Vec d)}

/-- The event `{t < T(U)}` that the path is still alive at time `t` is measurable. -/
theorem llmarkov_measurableSet_alive (hU : IsOpen U) (t : ℝ≥0) :
    MeasurableSet {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U w} :=
  measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime U hU)

/-- The killed observable `w ↦ φ(w t) 1_{t<T(U)}` is measurable on path space. -/
theorem llmarkov_measurable_killedObs {β : Type*} [Zero β] [MeasurableSpace β] (hU : IsOpen U)
    (t : ℝ≥0) {φ : Vec d → β} (hφ : Measurable φ) :
    Measurable fun w : ContinuousPath (Vec d) ↦
      {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ φ (w t)) w :=
  (hφ.comp (ContinuousPath.measurable_coordinateProcess t)).indicator
    (llmarkov_measurableSet_alive hU t)

/-- Measurability of `P^U_t φ` in the start. -/
theorem llmarkov_killedLintegral_measurable (hU : IsOpen U) (t : ℝ≥0) {φ : Vec d → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable (killedLintegral hd hγ ν m ω U t φ) := by
  have hf := llmarkov_measurable_killedObs hU t hφ
  exact Measurable.lintegral_kernel
    (κ := (⟨_, llmarkov_measurable_kernel hd hγ ν m ω⟩ : Kernel (Vec d) (ContinuousPath (Vec d)))) hf


/-- `P^U_t φ ≤ c` when `φ ≤ c` (the operators are sub-Markov). -/
theorem llmarkov_killedLintegral_le {φ : Vec d → ℝ≥0∞} {c : ℝ≥0∞} (hφ : ∀ y, φ y ≤ c) (t : ℝ≥0)
    (x : Vec d) : killedLintegral hd hγ ν m ω U t φ x ≤ c := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  calc killedLintegral hd hγ ν m ω U t φ x ≤ ∫⁻ _, c ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure :=
        lintegral_mono fun w ↦ (Set.indicator_le_self _ _ w).trans (hφ _)
    _ = c := by simp

/-- Jensen: `(P^U_t φ)² ≤ P^U_t (φ²)`. -/
theorem llmarkov_killedLintegral_sq_le (hU : IsOpen U) (t : ℝ≥0) {φ : Vec d → ℝ≥0∞}
    (hφ : Measurable φ) (x : Vec d) :
    killedLintegral hd hγ ν m ω U t φ x ^ 2 ≤
      killedLintegral hd hγ ν m ω U t (fun y ↦ φ y ^ 2) x := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  have hf := llmarkov_measurable_killedObs hU t hφ
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (cutoffDiffusion hd hγ ν m ω x).toMeasure
    Real.HolderConjugate.two_two (aemeasurable_const (b := (1 : ℝ≥0∞))) hf.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one] at h
  unfold killedLintegral
  refine (pow_le_pow_left' h 2).trans ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  refine le_of_eq ?_
  simp only [Nat.cast_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    inv_mul_cancel₀, ENNReal.rpow_one]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
  · simp [Set.indicator, hw]
  · simp [Set.indicator, hw]



end LagrangianIntermittency.Process
