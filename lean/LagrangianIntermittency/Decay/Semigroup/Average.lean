module

public import LagrangianIntermittency.Process.Markov.KilledReal
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import LagrangianIntermittency.Paths.Measurable.Kernel
import LagrangianIntermittency.Process.Markov.Restart
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Time averages of the killed semigroup (Proposition 4.8, Step 1)

`sections/12-decay.tex:12`. For the killed semigroup `P_t` of the cutoff diffusion in `U`, a bounded
Borel `g` and a smooth `ρ` with compact support in `(0, ∞)`, the function
`u(t, x) = ∫_0^∞ ρ(r − t) P_r g(x) dr` of the paper (`lldec1a_avg`). It is smooth in `t`, with
`∂_t u[ρ] = u[−ρ']`, so `|∂_t^j u| ≤ sup|g| ‖ρ^{(j)}‖_{L¹}`; for `t ≥ 0` it satisfies
`P_s u(t) = u(t + s)`, so that `u(t) = P_t g_ρ` with `g_ρ = u(0)`. The weight `ρ` need not be
nonnegative: the derivatives of `u`, and its time transforms, are of the same form.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal Convolution

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v}) (m : ℤ)
  (ω : ℤ → ShellField d) {U : Set (Vec d)} {ρ : ℝ → ℝ} {g : Vec d → ℝ} {C : ℝ}

/-- The time average `u[ρ](t, x) = ∫_0^∞ ρ(r − t) P_r g(x) dr` of the killed semigroup of the cutoff
diffusion in `U`; `u(0) = g_ρ`, and `u(t) = P_t g_ρ` for `t ≥ 0`. -/
@[expose] noncomputable def lldec1a_avg (U : Set (Vec d)) (ρ : ℝ → ℝ) (g : Vec d → ℝ) (t : ℝ)
    (x : Vec d) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), ρ (r - t) * killedIntegral hd hγ ν m ω U r.toNNReal g x

/-- `(r, x) ↦ P_r g(x)` is jointly measurable. -/
theorem lldec1a_measurable_killed (hU : IsOpen U) (hg : Measurable g) :
    Measurable fun p : ℝ × Vec d ↦ killedIntegral hd hγ ν m ω U p.1.toNNReal g p.2 := by
  let κ : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨_, llmarkov_measurable_kernel hd hγ ν m ω⟩
  have : IsMarkovKernel κ := ⟨fun x ↦ (cutoffDiffusion hd hγ ν m ω x).2⟩
  have htime : Measurable fun q : (ℝ × Vec d) × ContinuousPath (Vec d) ↦ q.1.1.toNNReal :=
    measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst)
  have hf : Measurable fun q : (ℝ × Vec d) × ContinuousPath (Vec d) ↦
      {q : (ℝ × Vec d) × ContinuousPath (Vec d) |
          (q.1.1.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q.2}.indicator
        (fun q ↦ g (q.2 q.1.1.toNNReal)) q :=
    (hg.comp (ContinuousEval.continuous_eval.measurable.comp
      (measurable_snd.prodMk htime))).indicator
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp htime)
        ((ContinuousPath.measurable_exitTime U hU).comp measurable_snd))
  exact (hf.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.comap Prod.snd measurable_snd)).measurable

/-- `|u[ρ](t, x)| ≤ sup|g| ‖ρ‖_{L¹}`. -/
theorem lldec1a_norm_avg_le (hρ : Integrable ρ) (hC : ∀ y, ‖g y‖ ≤ C) (t : ℝ) (x : Vec d) :
    ‖lldec1a_avg hd hγ ν m ω U ρ g t x‖ ≤ C * ∫ r, ‖ρ r‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hi : Integrable fun r ↦ C * ‖ρ (r - t)‖ := (hρ.comp_sub_right t).norm.const_mul C
  refine (norm_integral_le_of_norm_le hi.restrict (ae_of_all _ fun r ↦ ?_)).trans
    ((setIntegral_le_integral hi (ae_of_all _ fun r ↦ by positivity)).trans_eq ?_)
  · rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (llmarkov_killedIntegral_norm_le hd hγ ν m ω hC _ _)
      (norm_nonneg _)
  · rw [integral_const_mul, integral_sub_right_eq_self (fun r ↦ ‖ρ r‖) t]

private theorem lldec1a_avg_eq_convolution (ρ : ℝ → ℝ) (g : Vec d → ℝ) (x : Vec d) :
    (fun t ↦ lldec1a_avg hd hγ ν m ω U ρ g t x) =
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ killedIntegral hd hγ ν m ω U r.toNNReal g x)
        ⋆[ContinuousLinearMap.mul ℝ ℝ] fun s ↦ ρ (-s) := by
  funext t
  rw [convolution_def, lldec1a_avg, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [hr, neg_sub, mul_comm]

private theorem lldec1a_locallyIntegrable (hU : IsOpen U) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) (x : Vec d) :
    LocallyIntegrable ((Set.Ioi (0 : ℝ)).indicator
      fun r ↦ killedIntegral hd hγ ν m ω U r.toNNReal g x) := by
  refine (locallyIntegrable_const C).mono
    (((lldec1a_measurable_killed hd hγ ν m ω hU hg).comp measurable_prodMk_right).indicator
      measurableSet_Ioi).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
  exact (norm_indicator_le_norm_self _ _).trans
    ((llmarkov_killedIntegral_norm_le hd hγ ν m ω hC _ _).trans (le_abs_self C))

/-- `∂_t u[ρ](t, x) = u[−ρ'](t, x)`. -/
theorem lldec1a_hasDerivAt_avg (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    (hU : IsOpen U) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C) (t : ℝ) (x : Vec d) :
    HasDerivAt (fun s ↦ lldec1a_avg hd hγ ν m ω U ρ g s x)
      (-lldec1a_avg hd hγ ν m ω U (deriv ρ) g t x) t := by
  have h := HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (lldec1a_locallyIntegrable hd hγ ν m ω hU hg hC x)
    (hρc.comp_homeomorph (Homeomorph.neg ℝ)) (hρ.comp contDiff_neg) t
  have e : deriv (ρ ∘ Homeomorph.neg ℝ) = fun s ↦ (fun r ↦ -deriv ρ r) (-s) :=
    funext fun s ↦ deriv_comp_neg ρ s
  rw [e, ← lldec1a_avg_eq_convolution hd hγ ν m ω (U := U) (fun r ↦ -deriv ρ r) g x] at h
  have e' : lldec1a_avg hd hγ ν m ω U (fun r ↦ -deriv ρ r) g t x =
      -lldec1a_avg hd hγ ν m ω U (deriv ρ) g t x := by
    simp only [lldec1a_avg, neg_mul, integral_neg]
  change HasDerivAt _ (lldec1a_avg hd hγ ν m ω U (fun r ↦ -deriv ρ r) g t x) t at h
  rw [e'] at h
  rwa [lldec1a_avg_eq_convolution hd hγ ν m ω (U := U) ρ g x]

/-- `t ↦ u[ρ](t, x)` is as smooth as `ρ`. -/
theorem lldec1a_contDiff_avg {n : ℕ∞} (hρ : ContDiff ℝ n ρ) (hρc : HasCompactSupport ρ)
    (hU : IsOpen U) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C) (x : Vec d) :
    ContDiff ℝ n fun t ↦ lldec1a_avg hd hγ ν m ω U ρ g t x := by
  rw [lldec1a_avg_eq_convolution hd hγ ν m ω ρ g x]
  exact HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hρc.comp_homeomorph (Homeomorph.neg ℝ)) (lldec1a_locallyIntegrable hd hγ ν m ω hU hg hC x)
    (hρ.comp contDiff_neg)

/-- `(t, x) ↦ u[ρ](t, x)` is jointly measurable. -/
theorem lldec1a_measurable_avg (hρ : Measurable ρ) (hU : IsOpen U) (hg : Measurable g) :
    Measurable fun p : ℝ × Vec d ↦ lldec1a_avg hd hγ ν m ω U ρ g p.1 p.2 := by
  have h : Measurable fun q : (ℝ × Vec d) × ℝ ↦
      ρ (q.2 - q.1.1) * killedIntegral hd hγ ν m ω U q.2.toNNReal g q.1.2 :=
    (hρ.comp (measurable_snd.sub (measurable_fst.comp measurable_fst))).mul
      ((lldec1a_measurable_killed hd hγ ν m ω hU hg).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))).measurable

/-- Joint measurability of `P_r (g(ω, ·))(x)` in `(ω, r, x)`. -/
theorem lldec1a_measurable_killed_joint (M : ABKModel d) {cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (hU : IsOpen U)
    {g : (ℤ → ShellField d) → Vec d → ℝ} (hg : Measurable (Function.uncurry g))
    (hC : ∀ ω y, ‖g ω y‖ ≤ C) :
    Measurable fun p : ((ℤ → ShellField d) × ℝ) × Vec d ↦
      killedIntegral hd hγ ν m p.1.1 U p.1.2.toNNReal (g p.1.1) p.2 := by
  let S := ((ℤ → ShellField d) × ℝ) × Vec d
  have htime : Measurable fun q : S × ContinuousPath (Vec d) ↦ q.1.1.2.toNNReal :=
    measurable_real_toNNReal.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hpart {h : (ℤ → ShellField d) → Vec d → ℝ} (hh : Measurable (Function.uncurry h)) :
      Measurable fun s : S ↦ ∫⁻ w,
        {w | (s.1.2.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
          (fun w ↦ ENNReal.ofReal (h s.1.1 (w s.1.2.toNNReal))) w
          ∂(cutoffDiffusion hd hγ ν m s.1.1 s.2).toMeasure := by
    have hΦ : Measurable fun q : S × ContinuousPath (Vec d) ↦
        {q : S × ContinuousPath (Vec d) |
            (q.1.1.2.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q.2}.indicator
          (fun q ↦ ENNReal.ofReal (h q.1.1.1 (q.2 q.1.1.2.toNNReal))) q :=
      ((hh.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (ContinuousEval.continuous_eval.measurable.comp
          (measurable_snd.prodMk htime)))).ennreal_ofReal).indicator
        (measurableSet_lt (measurable_coe_nnreal_ennreal.comp htime)
          ((ContinuousPath.measurable_exitTime U hU).comp measurable_snd))
    exact Paths.measurable_lintegral_cutoffDiffusion M hM hc hd hγ ν m
      (f := fun s : S ↦ (s.1.1, s.2)) ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      hΦ
  have key := (hpart hg).ennreal_toReal.sub
    (hpart (h := fun ω y ↦ -g ω y) hg.neg).ennreal_toReal
  convert key using 1
  funext s
  have := (cutoffDiffusion hd hγ ν m s.1.1 s.2).2
  have hi : Integrable (fun w : ContinuousPath (Vec d) ↦
      {w | (s.1.2.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ g s.1.1 (w s.1.2.toNNReal)) w)
      (cutoffDiffusion hd hγ ν m s.1.1 s.2).toMeasure :=
    Integrable.of_bound (llmarkov_measurable_killedObs hU _
      (hg.comp measurable_prodMk_left)).aestronglyMeasurable C
      (ae_of_all _ fun w ↦ (norm_indicator_le_norm_self _ _).trans (hC _ _))
  rw [killedIntegral, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  simp only [Pi.sub_apply]
  congr 2 <;>
  · refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ {w : ContinuousPath (Vec d) |
        (s.1.2.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w} <;> simp [hw]

/-- Joint measurability of `u[ρ]` in `(ω, t, x)`, for `g` depending measurably on the sample. -/
theorem lldec1a_measurable_avg_joint (M : ABKModel d) {cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hU : IsOpen U) (hρ : Measurable ρ)
    {g : (ℤ → ShellField d) → Vec d → ℝ} (hg : Measurable (Function.uncurry g))
    (hC : ∀ ω y, ‖g ω y‖ ≤ C) :
    Measurable fun p : ((ℤ → ShellField d) × ℝ) × Vec d ↦
      lldec1a_avg hd hγ ν m p.1.1 U ρ (g p.1.1) p.1.2 p.2 := by
  have h : Measurable fun q : (((ℤ → ShellField d) × ℝ) × Vec d) × ℝ ↦
      ρ (q.2 - q.1.1.2) * killedIntegral hd hγ ν m q.1.1.1 U q.2.toNNReal (g q.1.1.1) q.1.2 :=
    (hρ.comp (measurable_snd.sub (measurable_snd.comp (measurable_fst.comp measurable_fst)))).mul
      ((lldec1a_measurable_killed_joint hd hγ ν m M hM hc hU hg hC).comp
        (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))).measurable

/-- **Semigroup identity** `P_s u(t) = u(t + s)` for `t, s ≥ 0` (12:12). At `t = 0`:
`u(s) = P_s g_ρ`. -/
theorem lldec1a_killed_avg (hρ : Integrable ρ) (hρ0 : tsupport ρ ⊆ Set.Ioi 0)
    (hU : IsOpen U) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C) {t : ℝ} (ht : 0 ≤ t) (s : ℝ≥0)
    (x : Vec d) :
    killedIntegral hd hγ ν m ω U s (lldec1a_avg hd hγ ν m ω U ρ g t) x =
      lldec1a_avg hd hγ ν m ω U ρ g (t + s) x := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  set μ := (cutoffDiffusion hd hγ ν m ω x).toMeasure
  set A : Set (ContinuousPath (Vec d)) := {w | (s : ℝ≥0∞) < ContinuousPath.exitTime U w}
  have hA : MeasurableSet A := llmarkov_measurableSet_alive hU s
  set F : ContinuousPath (Vec d) → ℝ → ℝ := fun w r ↦
    ρ (r - t) * A.indicator (fun w ↦ killedIntegral hd hγ ν m ω U r.toNNReal g (w s)) w
  have hF : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Set.Ioi 0))) := by
    have hm : Measurable fun q : ContinuousPath (Vec d) × ℝ ↦ A.indicator
        (fun w ↦ killedIntegral hd hγ ν m ω U q.2.toNNReal g (w s)) q.1 :=
      ((lldec1a_measurable_killed hd hγ ν m ω hU hg).comp (measurable_snd.prodMk
        ((ContinuousPath.measurable_coordinateProcess s).comp measurable_fst))).indicator
        (hA.preimage measurable_fst)
    exact (((hρ.comp_sub_right t).restrict).comp_snd μ).mul_bdd hm.aestronglyMeasurable
      (ae_of_all _ fun q ↦ (norm_indicator_le_norm_self (s := A) _ _).trans
        (llmarkov_killedIntegral_norm_le hd hγ ν m ω hC _ _))
  set H : ℝ → ℝ := fun r ↦ ρ (r - (t + s)) * killedIntegral hd hγ ν m ω U r.toNNReal g x
  have hstep : ∀ r ∈ Set.Ioi (0 : ℝ), ∫ w, F w r ∂μ = H (r + s) := by
    intro r hr
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    have e : (r + (s : ℝ)).toNNReal = s + r.toNNReal := by
      rw [Real.toNNReal_add hr0 s.coe_nonneg, Real.toNNReal_coe, add_comm]
    simp only [F, H, integral_const_mul, e]
    rw [llmarkov_killedIntegral_add hd hγ ν m ω hU s r.toNNReal hg hC x,
      show r + (s : ℝ) - (t + s) = r - t by ring]
    rfl
  calc killedIntegral hd hγ ν m ω U s (lldec1a_avg hd hγ ν m ω U ρ g t) x
      = ∫ w, (∫ r in Set.Ioi (0 : ℝ), F w r) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        change A.indicator (fun w ↦ lldec1a_avg hd hγ ν m ω U ρ g t (w s)) w = _
        by_cases hw : w ∈ A <;> simp [F, hw, lldec1a_avg]
    _ = ∫ r in Set.Ioi (0 : ℝ), ∫ w, F w r ∂μ := integral_integral_swap hF
    _ = ∫ r in Set.Ioi (0 : ℝ), H (r + s) := setIntegral_congr_fun measurableSet_Ioi hstep
    _ = ∫ r in Set.Ioi (s : ℝ), H r := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_right_eq_self ((Set.Ioi (s : ℝ)).indicator H) (s : ℝ)]
        refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        simp only [Set.indicator, Set.mem_Ioi, lt_add_iff_pos_left]
    _ = ∫ r in Set.Ioi (0 : ℝ), H r := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (Set.Ioi_subset_Ioi s.coe_nonneg) fun r hr ↦ ?_).symm
        have hrs : r ≤ s := not_lt.1 hr.2
        have h0 : ρ (r - (t + s)) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
          have : (0 : ℝ) < r - (t + s) := hρ0 h
          linarith
        simp only [H, h0, zero_mul]

end LagrangianIntermittency.Decay
