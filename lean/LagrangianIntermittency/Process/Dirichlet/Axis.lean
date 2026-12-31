module

public import AnomalousScaling.Frozen.Defs.coeffField
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
public import Mathlib.Probability.Martingale.Basic
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import LagrangianIntermittency.Process.Dirichlet.Martingale
import SpontaneousStochasticity.Resolvent.Weak
import SpontaneousStochasticity.Viscous.Stopped.Dirichlet
import SpontaneousStochasticity.Viscous.Stopped.StoppedEvaluation

/-!
# The Dirichlet problem and its martingale on axis-parallel cubes (*Lagrangian intermittency*, Proposition 4.4(b), 07:23–26)

For a regular sample `ω`, a solution `w ∈ g + H¹₀(U)` of `-∇·a_m∇w = f` on an axis-parallel cube
`U` has a continuous representative `W`, equal to `g` off `U`, and
`W(X_{t∧T}) + ∫_0^{t∧T} f(X_s) ds` is a martingale under `𝖯^x_ω`, `x ∈ U`.
-/

public section

open MeasureTheory Homogenization MarkovProcess SpontaneousStochasticity AnomalousScaling Set
open DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.Process

variable {d : ℕ}

open scoped Classical in
/-- **Proposition 4.4(b) on an axis-parallel cube** (`01-statements.tex:505`, `07:23–26`), for any
regular sample. -/
theorem ljdir_axis (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d) (m : ℤ)
    {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : openCube z r →ᵇ ℝ) (g : Vec d → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (w : H1Function (openCube z r))
    (hw0 : ∃ v : H10Function (openCube z r), ∀ᵐ x ∂volume.restrict (openCube z r),
      w.toFun x = g x + v.toH1Function.toFun x)
    (hw : IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (openCube z r)
      (fun x ↦ if hx : x ∈ openCube z r then f ⟨x, hx⟩ else 0) w) :
    ∃ W : Vec d → ℝ, Continuous W ∧ (∀ x ∉ openCube z r, W x = g x) ∧
      (∀ᵐ x ∂volume.restrict (openCube z r), W x = w.toFun x) ∧
      ∀ x ∈ openCube z r,
        (∫⁻ p, ContinuousPath.exitTime (openCube z r) p
          ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure) < ⊤ ∧
        Martingale (fun (t : ℝ≥0) (p : ContinuousPath (Vec d)) ↦
            W (p (stoppedTime (openCube z r) t p)) +
              ∫ s in Set.Ico (0 : ℝ) (stoppedTime (openCube z r) t p),
                (if hs : p s.toNNReal ∈ openCube z r then f ⟨p s.toNNReal, hs⟩ else 0))
          ContinuousPath.canonicalFiltration
          (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure := by
  have : NeZero d := ⟨by omega⟩
  have hQd := Viscous.viscousCube_domain z r
  have hQ : IsOpen (openCube z r) := hQd.isOpen
  let j : OmegaReg d γ := ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩
  let L := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
  have hL : IsViscousPathFamily hγ j ⟨M.nu, M.nu_pos⟩ L :=
    ((cutoffDiffusion_spec hd hγ ⟨M.nu, M.nu_pos⟩ m ω).1 hω).1
  obtain ⟨_, hM⟩ := hL.1
  obtain ⟨K, hK, hcoeff⟩ :=
    coeffField_eq_anchoredStream_truncateShells hγ M.nu m (ω := ω) hω
  let F : Vec d → ℝ := Viscous.extendCubeDatum (openCube z r) f
  have hF (y : Vec d) (inst : Decidable (y ∈ openCube z r)) :
      @dite ℝ (y ∈ openCube z r) inst (fun hs => f ⟨y, hs⟩) (fun _ => 0) = F y := by
    simp only [F, Viscous.extendCubeDatum_apply]
    by_cases hs : y ∈ openCube z r
    · rw [dite_eq_left hs, dite_eq_left hs]
    · rw [dite_eq_right hs, dite_eq_right hs]
  simp only [hF] at hw ⊢
  -- the cutoff field differs from SS's coefficient by a constant skew matrix (07:9–11)
  have hcf : (coeffField M.nu m ω).toFun =
      fun x => (Viscous.viscousAnalyticData hγ j ⟨M.nu, M.nu_pos⟩ hd).a x + K :=
    funext hcoeff
  rw [hcf] at hw
  have hu := (Resolvent.killedWeak_add_skew_const hK).1 hw
  obtain ⟨v, hv0⟩ := hw0
  let q := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQd
    (hg.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
  have hq : q.toFun = g := rfl
  have hwg : MemH10 (openCube z r) (fun y => w.toFun y - g y) := by
    have h := memH10_of_ae_eq_h10 hQd (w - q) v (hv0.mono fun x hx => by
      simp only [H1Function.sub_toFun, hq, hx, add_sub_cancel_left])
    simpa only [H1Function.sub_toFun, hq] using h
  obtain ⟨W, hWg, hWw, hdyn⟩ := Viscous.viscous_stopped_dirichlet hd hL z hr f g hg w hwg hu
  refine ⟨W, W.continuous, hWg, hWw.mono fun x hx => hx.symm, fun x hx =>
    ⟨Viscous.viscous_mean_exit_finite hL z hr hx, ?_⟩⟩
  -- a bounded modification of `W` agreeing with it on the closed cube
  obtain ⟨C, hC⟩ := (Viscous.viscousCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
    |>.exists_bound_of_continuousOn W.continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (subset_closure hx))
  let V : Vec d → ℝ := fun y => max (-C) (min C (W y))
  have hVW : ∀ y ∈ closure (openCube z r), V y = W y := by
    intro y hy
    have h := abs_le.mp (hC y hy)
    simp only [V, min_eq_right h.2, max_eq_right h.1]
  have hVm : Measurable V := (continuous_const.max (continuous_const.min W.continuous)).measurable
  have hVC (y : Vec d) : ‖V y‖ ≤ C :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hFm : Measurable F := Viscous.measurable_extendCubeDatum z r f
  have hFD (y : Vec d) : ‖F y‖ ≤ ‖f‖ := Viscous.abs_extendCubeDatum_le_norm z r f y
  have htrunc (t : ℝ≥0) (p : ContinuousPath (Vec d)) :
      ContinuousPath.exitTimeTrunc (openCube z r) t p = stoppedTime (openCube z r) t p := by
    have h : ((ContinuousPath.exitTimeTrunc (openCube z r) t p : ℝ≥0) : ℝ≥0∞) =
        min (ContinuousPath.exitTime (openCube z r) p) (t : ℝ≥0∞) :=
      ContinuousPath.coe_exitTimeTrunc (openCube z r) t p
    rw [min_comm] at h
    simp only [stoppedTime, ← h, ENNReal.toNNReal_coe]
  have hmem (y : Vec d) (hy : y ∈ openCube z r) (t : ℝ≥0) :
      ∀ᵐ p ∂(L y).toMeasure, p (stoppedTime (openCube z r) t p) ∈ closure (openCube z r) :=
    (Viscous.ae_viscous_stopped_mem_closure hM hQ t hy).mono fun p hp => htrunc t p ▸ hp
  have hVae (y : Vec d) (hy : y ∈ openCube z r) (t : ℝ≥0) :
      (fun p : ContinuousPath (Vec d) => V (p (stoppedTime (openCube z r) t p))) =ᵐ[(L y).toMeasure]
        fun p => W (p (stoppedTime (openCube z r) t p)) :=
    (hmem y hy t).mono fun p hp => hVW _ hp
  have hocc (t : ℝ≥0) (p : ContinuousPath (Vec d)) :
      Viscous.cubeStoppedIntegral (openCube z r) t f p =
        ∫ s in Ico (0 : ℝ) (stoppedTime (openCube z r) t p), F (p s.toNNReal) := by
    rw [Viscous.cubeStoppedIntegral_eq_interval, htrunc, integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
  have hdynV : ∀ y ∈ openCube z r, ∀ t : ℝ≥0, (∫ p, (V (p (stoppedTime (openCube z r) t p)) +
      ∫ s in Ico (0 : ℝ) (stoppedTime (openCube z r) t p), F (p s.toNNReal))
        ∂(L y).toMeasure) = V y := by
    intro y hy t
    have hVi : Integrable (fun p : ContinuousPath (Vec d) => V (p (stoppedTime (openCube z r) t p)))
        (L y).toMeasure :=
      Integrable.of_bound (hVm.comp
        (Paths.measurable_eval_stoppedTime hQ t)).aestronglyMeasurable C
        (ae_of_all _ fun p => hVC _)
    have hJi : Integrable (fun p : ContinuousPath (Vec d) =>
        ∫ s in Ico (0 : ℝ) (stoppedTime (openCube z r) t p), F (p s.toNNReal)) (L y).toMeasure := by
      have hJm := (ljdir_stronglyAdapted hQ (V := 0) measurable_const hFm t).mono
        (ContinuousPath.canonicalFiltration.le t)
      simp only [Pi.zero_apply, zero_add] at hJm
      refine Integrable.of_bound hJm.aestronglyMeasurable (‖f‖ * t) (ae_of_all _ fun p => ?_)
      refine (norm_setIntegral_le_of_norm_le_const measure_Ico_lt_top fun s _ => hFD _).trans ?_
      rw [Real.volume_real_Ico_of_le (NNReal.coe_nonneg _), sub_zero]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ljdir_stoppedTime_le _ t p))
        (norm_nonneg _)
    have hW := hdyn t y hy
    simp only [htrunc, hocc] at hW
    rw [integral_add hVi hJi, integral_congr_ae (hVae y hy t), hW, sub_add_cancel,
      hVW y (subset_closure hy)]
  have hmart := ljdir_martingale_of_dynkin hM hQ hVm hVC hFm hFD hdynV x
  have heq (t : ℝ≥0) :
      (fun p : ContinuousPath (Vec d) => V (p (stoppedTime (openCube z r) t p)) +
        ∫ s in Ico (0 : ℝ) (stoppedTime (openCube z r) t p), F (p s.toNNReal)) =ᵐ[(L x).toMeasure]
      fun p => W (p (stoppedTime (openCube z r) t p)) +
        ∫ s in Ico (0 : ℝ) (stoppedTime (openCube z r) t p), F (p s.toNNReal) :=
    (hVae x hx t).mono fun p hp => congrArg (· + _) hp
  exact ⟨ljdir_stronglyAdapted hQ W.continuous.measurable hFm, fun s t hst =>
    (condExp_congr_ae (heq t).symm).trans ((hmart.condExp_ae_eq hst).trans (heq s))⟩

end LagrangianIntermittency.Process
