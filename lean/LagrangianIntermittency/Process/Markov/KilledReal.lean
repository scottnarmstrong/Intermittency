module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Process.Markov.Killed
import LagrangianIntermittency.Process.Markov.Restart
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import SpontaneousStochasticity.Viscous.Tests.Restart
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral
import LagrangianIntermittency.Process.Duality.Occupation
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The killed semigroup of the cutoff diffusion (bounded real observables)

`sections/10-invariance.tex:25, :81`, `11:51`, `13:55`: `P^U_t f(x) = 𝔼^x_ω[f(X_t) 1_{t<T(U)}]` for bounded
Borel `f : ℝ^d → ℝ`: the bound `|P^U_t f| ≤ sup|f|`, the semigroup identity `P^U_{t+s} = P^U_t ∘ P^U_s`,
measurability, and `∫_U |P^U_t f|² ≤ ∫_U f²` on axis cubes.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- The killed operator `P^U_t f (x) = 𝔼^x_ω[f(X_t) 1_{t<T(U)}]` of the cutoff diffusion on a
real observable (meaningful for bounded Borel `f`). -/
@[expose] noncomputable def killedIntegral (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) (U : Set (Vec d)) (t : ℝ≥0)
    (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ w, {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ f (w t)) w
    ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure

variable (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v}) (m : ℤ)
  (ω : ℤ → ShellField d) {U : Set (Vec d)}

/-- `|P^U_t f| ≤ sup |f|`. -/
theorem llmarkov_killedIntegral_norm_le {f : Vec d → ℝ} {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (t : ℝ≥0)
    (x : Vec d) : ‖killedIntegral hd hγ ν m ω U t f x‖ ≤ C := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun w ↦ ?_)).trans (by simp)
  by_cases hw : w ∈ {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
  · simpa [Set.indicator, hw] using hC _
  · simpa [Set.indicator, hw] using (norm_nonneg _).trans (hC 0)

/-- Measurability of `P^U_t f` in the start. -/
theorem llmarkov_killedIntegral_measurable (hU : IsOpen U) (t : ℝ≥0) {f : Vec d → ℝ}
    (hf : Measurable f) : Measurable (killedIntegral hd hγ ν m ω U t f) :=
  ((llmarkov_measurable_killedObs hU t hf).stronglyMeasurable.integral_kernel
    (κ := (⟨_, llmarkov_measurable_kernel hd hγ ν m ω⟩ : Kernel (Vec d) (ContinuousPath (Vec d))))).measurable

/-- `|P^U_t f| ≤ P^U_t |f|`, with the `[0,∞]`-valued operator. -/
theorem llmarkov_killedIntegral_norm_le_killedLintegral (hU : IsOpen U) (t : ℝ≥0) {f : Vec d → ℝ}
    (hf : Measurable f) (x : Vec d) :
    ‖killedIntegral hd hγ ν m ω U t f x‖ ≤
      (killedLintegral hd hγ ν m ω U t (fun y ↦ ‖f y‖ₑ) x).toReal := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [integral_norm_eq_lintegral_enorm (llmarkov_measurable_killedObs hU t hf).aestronglyMeasurable]
  simp only [killedLintegral, enorm_indicator_eq_indicator_enorm]

/-- **Semigroup property** `P^U_{t+s} f = P^U_t (P^U_s f)` for bounded Borel `f` and open `U`
(Proposition 4.4(a)). -/
theorem llmarkov_killedIntegral_add (hU : IsOpen U) (t s : ℝ≥0) {f : Vec d → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (x : Vec d) :
    killedIntegral hd hγ ν m ω U (t + s) f x =
      killedIntegral hd hγ ν m ω U t (killedIntegral hd hγ ν m ω U s f) x := by
  have hF : Measurable fun v : ContinuousPath (Vec d) ↦
      {w | (s : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ f (w s)) v :=
    (hf.comp (ContinuousPath.measurable_coordinateProcess s)).indicator
      (measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime U hU))
  have hFb (v : ContinuousPath (Vec d)) : ‖{w : ContinuousPath (Vec d) |
      (s : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ f (w s)) v‖ ≤ C := by
    by_cases hv : v ∈ {w : ContinuousPath (Vec d) | (s : ℝ≥0∞) < ContinuousPath.exitTime U w}
    · simpa [Set.indicator, hv] using hC _
    · simpa [Set.indicator, hv] using (norm_nonneg _).trans (hC 0)
  have hshift := ContinuousPath.measurable_shift_fixed (alpha := Vec d) t
  unfold killedIntegral
  simp only [llmarkov_indicator_add]
  by_cases hω : ω ∈ OmegaReg d γ
  · obtain ⟨K, hK⟩ := (((cutoffDiffusion_spec hd hγ ν m ω).1 hω).1).1
    have h := Viscous.integral_viscous_restart_before_exit hK hU x t hF hFb (g := fun _ ↦ 1)
      measurable_const (D := 1) (fun _ ↦ by simp)
    simpa only [one_mul, Set.indicator, Set.mem_ofPred_eq] using h
  · have hL (y : Vec d) : (cutoffDiffusion hd hγ ν m ω y).toMeasure =
        Measure.dirac (ContinuousMap.const NNReal y) := by
      rw [(cutoffDiffusion_spec hd hγ ν m ω).2 hω y]; rfl
    have hsh : ContinuousPath.shift t (ContinuousMap.const NNReal x : ContinuousPath (Vec d)) =
        ContinuousMap.const NNReal x := by ext; rfl
    have hconst : Measurable fun y : Vec d ↦ (ContinuousMap.const NNReal y : ContinuousPath (Vec d)) :=
      (ContinuousMap.continuous_const' (X := NNReal)).measurable
    have hint (y : Vec d) : ∫ v, {w : ContinuousPath (Vec d) |
        (s : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ f (w s)) v
          ∂(cutoffDiffusion hd hγ ν m ω y).toMeasure =
        {w : ContinuousPath (Vec d) | (s : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
          (fun w ↦ f (w s)) (ContinuousMap.const NNReal y) := by
      rw [hL, integral_dirac' _ _ hF.stronglyMeasurable]
    have halive : MeasurableSet {w : ContinuousPath (Vec d) |
        (t : ℝ≥0∞) < ContinuousPath.exitTime U w} :=
      measurableSet_lt measurable_const (ContinuousPath.measurable_exitTime U hU)
    simp only [hint]
    simp only [hL]
    refine (integral_dirac' _ _ ((hF.comp hshift).indicator halive).stronglyMeasurable).trans
      (Eq.trans ?_ (integral_dirac' _ _ ((hF.comp (hconst.comp
        (ContinuousPath.measurable_coordinateProcess t))).indicator halive).stronglyMeasurable).symm)
    simp only [Set.indicator, Function.comp_apply, hsh]
    rfl

/-- Passing a `[0,∞]`-valued inequality of integrals on a finite measure to real integrals of the
`toReal`s, for functions bounded by a finite constant. -/
private theorem integral_toReal_le_of_lintegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {a b : α → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hac : ∀ y, a y ≤ c) (hbc : ∀ y, b y ≤ c)
    (h : ∫⁻ y, a y ∂μ ≤ ∫⁻ y, b y ∂μ) :
    ∫ y, (a y).toReal ∂μ ≤ ∫ y, (b y).toReal ∂μ := by
  rw [integral_toReal ha.aemeasurable (ae_of_all _ fun y ↦ (hac y).trans_lt hc.lt_top),
    integral_toReal hb.aemeasurable (ae_of_all _ fun y ↦ (hbc y).trans_lt hc.lt_top)]
  refine ENNReal.toReal_mono ?_ h
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (measure_ne_top μ Set.univ)) ?_
  simpa using lintegral_mono hbc (μ := μ)

/-- Common core of the `L¹` and `L²` contractions: if `(P^U_t |f|)^p ≤ P^U_t |f|^p` pointwise
(Jensen), then `∫_U |P^U_t f|^p ≤ ∫_U |f|^p` on an axis cube. -/
private theorem killedIntegral_pow_subinvariance (M : ABKModel d) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (hω : ω ∈ OmegaReg d γ) (t : ℝ≥0) {f : Vec d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (p : ℕ)
    (hJ : ∀ x, killedLintegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) t (fun y ↦ ‖f y‖ₑ) x ^ p ≤
      killedLintegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) t (fun y ↦ ‖f y‖ₑ ^ p) x) :
    ∫ x in openCube z r, ‖killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) t f x‖ ^ p ≤
      ∫ x in openCube z r, ‖f x‖ ^ p := by
  have hU : IsOpen (openCube z r) := (Resolvent.killed_openCube_domain z r).isOpen
  have := (Resolvent.killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  have hφ : Measurable fun y ↦ ‖f y‖ₑ := hf.enorm
  have hP := llmarkov_killedLintegral_measurable hd hγ ν m ω hU t hφ
  have hle (y : Vec d) : ‖f y‖ₑ ≤ ENNReal.ofReal C := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC y)
  have hPle (x : Vec d) := llmarkov_killedLintegral_le hd hγ ν m ω (U := openCube z r) hle t x
  have key := integral_toReal_le_of_lintegral_le (μ := volume.restrict (openCube z r))
    (a := fun x ↦ killedLintegral hd hγ ν m ω (openCube z r) t (fun y ↦ ‖f y‖ₑ) x ^ p)
    (b := fun y ↦ ‖f y‖ₑ ^ p) (hP.pow_const p) (hφ.pow_const p)
    (c := ENNReal.ofReal C ^ p) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (fun x ↦ pow_le_pow_left' (hPle x) p) (fun y ↦ pow_le_pow_left' (hle y) p)
    ((lintegral_mono hJ).trans
      (ljdual_subinvariance hd hγ M m hω z hr (fun y ↦ ‖f y‖ₑ ^ p) (hφ.pow_const p) t).1)
  refine le_trans ?_ (key.trans_eq ?_)
  · refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) ?_
      (ae_of_all _ fun x ↦ ?_)
    · refine Integrable.of_bound (C := C ^ p) (hP.pow_const p).ennreal_toReal.aestronglyMeasurable ?_
      exact ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_pow]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg
          (ENNReal.toReal_le_of_le_ofReal ((norm_nonneg _).trans (hC 0)) (hPle x)) p
    · simp only [ENNReal.toReal_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (llmarkov_killedIntegral_norm_le_killedLintegral hd hγ ν m ω hU t hf x) p
  · exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [ENNReal.toReal_pow])

/-- **`L¹` contraction on an axis cube** (Proposition 4.4(c), `11:51`): for `ω ∈ Ω_♮`, `U = z + (−r,r)^d` and
bounded Borel `f`, `∫_U |P^U_t f| ≤ ∫_U |f|`. -/
theorem llmarkov_killedIntegral_norm_subinvariance (M : ABKModel d) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (hω : ω ∈ OmegaReg d γ) (t : ℝ≥0) {f : Vec d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) :
    ∫ x in openCube z r, ‖killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) t f x‖ ≤
      ∫ x in openCube z r, ‖f x‖ := by
  simpa using killedIntegral_pow_subinvariance hd hγ m ω M z hr hω t hf hC 1 (by simp)

/-- **`L²` contraction on an axis cube** (Proposition 4.4(c), `11:51`): for `ω ∈ Ω_♮`, `U = z + (−r,r)^d` and
bounded Borel `f`, `∫_U (P^U_t f)² ≤ ∫_U f²`. -/
theorem llmarkov_killedIntegral_sq_subinvariance (M : ABKModel d) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (hω : ω ∈ OmegaReg d γ) (t : ℝ≥0) {f : Vec d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) :
    ∫ x in openCube z r, killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) t f x ^ 2 ≤
      ∫ x in openCube z r, f x ^ 2 := by
  simpa using killedIntegral_pow_subinvariance hd hγ m ω M z hr hω t hf hC 2
    (llmarkov_killedLintegral_sq_le hd hγ _ m ω (Resolvent.killed_openCube_domain z r).isOpen t
      hf.enorm)

end LagrangianIntermittency.Process
