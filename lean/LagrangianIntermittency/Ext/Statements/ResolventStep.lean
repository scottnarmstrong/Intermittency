module

public import LagrangianIntermittency.Process.Markov.Killed
public import SpontaneousStochasticity.Brown.Contraction
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Process.Markov.Restart
import SpontaneousStochasticity.KBridge.Occupation
import SpontaneousStochasticity.Resolvent.Killed.Representative
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Stopped.Observation
import SpontaneousStochasticity.Viscous.Exist.Compact
import SpontaneousStochasticity.Viscous.Exist.Euclidean
import SpontaneousStochasticity.Viscous.Exist.Transport
import SpontaneousStochasticity.Viscous.Kernel.Identification
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# The killed resolvent of a nonnegative Borel function (Lemma 13.1(a), `k = 1`)

For `ω ∈ Ω_♮`, `λ ≥ 0` and a bounded Borel `F ≥ 0`, the killed resolvent of the cutoff diffusion on
an axis cube `U` has a nonnegative continuous representative which vanishes off `U` and equals
`∫_0^∞ e^{-λt} 𝔼^x_ω[F(X_t) 1_{t<T(U)}] dt` at every `x ∈ U`. The file also has the facts on the
`[0,∞]`-valued killed operators which the powers of the resolvent need: they see their argument on
`U` only, they form a semigroup, and they commute with weighted time integrals.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open AnomalousScaling SpontaneousStochasticity
open SpontaneousStochasticity.Resolvent SpontaneousStochasticity.Viscous
open SpontaneousStochasticity.Brown SpontaneousStochasticity.Stopped
open ZeroTraceSobolev
open LagrangianIntermittency.Process
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Statements

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v}) (m : ℤ)

/-- The killed operator depends on the values of its argument in `U` only. -/
theorem killedLintegral_congr_on (ω : ℤ → ShellField d) {U : Set (Vec d)} (t : ℝ≥0)
    {φ ψ : Vec d → ℝ≥0∞} (h : ∀ y ∈ U, φ y = ψ y) (x : Vec d) :
    killedLintegral hd hγ ν m ω U t φ x = killedLintegral hd hγ ν m ω U t ψ x := by
  unfold killedLintegral
  refine lintegral_congr fun w ↦ Set.indicator_congr (fun w hw ↦ h _ ?_) ▸ rfl
  by_contra hn
  exact absurd (ContinuousPath.exitTime_le_of_notMem U w t hn) (not_le.2 hw)

/-- **Semigroup property** `P^U_{t+s} φ = P^U_t (P^U_s φ)` for `[0,∞]`-valued Borel `φ`. -/
theorem killedLintegral_add (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U) (t s : ℝ≥0)
    {φ : Vec d → ℝ≥0∞} (hφ : Measurable φ) (x : Vec d) :
    killedLintegral hd hγ ν m ω U (t + s) φ x =
      killedLintegral hd hγ ν m ω U t (killedLintegral hd hγ ν m ω U s φ) x := by
  have h := llmarkov_restart hd hγ ν m ω hU x t (G := fun _ ↦ 1) measurable_const
    (llmarkov_measurable_killedObs hU s hφ)
  simp only [one_mul] at h
  unfold killedLintegral
  simp only [llmarkov_indicator_add]
  exact h

/-- Joint measurability of `(x, t) ↦ P^U_t φ(x)`. -/
theorem killedLintegral_measurable_prod (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    {φ : Vec d → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun p : Vec d × ℝ ↦ killedLintegral hd hγ ν m ω U p.2.toNNReal φ p.1 := by
  let κ : Kernel (Vec d) (ContinuousPath (Vec d)) := ⟨_, llmarkov_measurable_kernel hd hγ ν m ω⟩
  have : IsMarkovKernel κ := ⟨fun x ↦ (cutoffDiffusion hd hγ ν m ω x).2⟩
  have hs : MeasurableSet {q : (Vec d × ℝ) × ContinuousPath (Vec d) |
      (q.1.2.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U q.2} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp
        (measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)))
      ((ContinuousPath.measurable_exitTime U hU).comp measurable_snd)
  have hf : Measurable fun q : (Vec d × ℝ) × ContinuousPath (Vec d) ↦ φ (q.2 q.1.2.toNNReal) :=
    hφ.comp (ContinuousEval.continuous_eval.measurable.comp (measurable_snd.prodMk
      (measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst))))
  exact (hf.indicator hs).lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)

/-- Measurability of `t ↦ P^U_t φ(x)`. -/
theorem killedLintegral_measurable_time (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    {φ : Vec d → ℝ≥0∞} (hφ : Measurable φ) (x : Vec d) :
    Measurable fun t : ℝ ↦ killedLintegral hd hγ ν m ω U t.toNNReal φ x :=
  Measurable.of_uncurry_left (f := fun y (t : ℝ) ↦ killedLintegral hd hγ ν m ω U t.toNNReal φ y)
    (killedLintegral_measurable_prod hd hγ ν m ω hU hφ)

private theorem killedLintegral_eq_setLIntegral (ω : ℤ → ShellField d) {U : Set (Vec d)}
    (hU : IsOpen U) (t : ℝ≥0) (φ : Vec d → ℝ≥0∞) (x : Vec d) :
    killedLintegral hd hγ ν m ω U t φ x =
      ∫⁻ w in {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}, φ (w t)
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure :=
  lintegral_indicator (llmarkov_measurableSet_alive hU t) _

/-- The killed operator commutes with a weighted time integral of killed operators. -/
theorem killedLintegral_timeIntegral (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    (r : ℝ≥0) {φ : Vec d → ℝ≥0∞} (hφ : Measurable φ) {W : ℝ → ℝ≥0∞} (hW : Measurable W)
    (x : Vec d) :
    killedLintegral hd hγ ν m ω U r
        (fun y ↦ ∫⁻ s in Set.Ioi (0 : ℝ), W s * killedLintegral hd hγ ν m ω U s.toNNReal φ y) x =
      ∫⁻ s in Set.Ioi (0 : ℝ), W s * killedLintegral hd hγ ν m ω U (r + s.toNNReal) φ x := by
  let μ := (cutoffDiffusion hd hγ ν m ω x).toMeasure
  let A : Set (ContinuousPath (Vec d)) := {w | (r : ℝ≥0∞) < ContinuousPath.exitTime U w}
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → Vec d → ℝ≥0∞,
      ∀ s, H s = killedLintegral hd hγ ν m ω U s.toNNReal φ := ⟨_, fun _ ↦ rfl⟩
  have : IsProbabilityMeasure μ := (cutoffDiffusion hd hγ ν m ω x).2
  have hev : Measurable fun w : ContinuousPath (Vec d) ↦ w r :=
    ContinuousPath.measurable_coordinateProcess r
  have hH (s : ℝ) : Measurable (H s) :=
    hHdef s ▸ llmarkov_killedLintegral_measurable hd hγ ν m ω hU s.toNNReal hφ
  have hHj : Measurable fun q : Vec d × ℝ ↦ H q.2 q.1 := by
    simp only [hHdef]
    exact killedLintegral_measurable_prod hd hγ ν m ω hU hφ
  have hpair : Measurable fun p : ContinuousPath (Vec d) × ℝ ↦ (p.1 r, p.2) :=
    (hev.comp measurable_fst).prodMk measurable_snd
  have hjoint : Measurable fun p : ContinuousPath (Vec d) × ℝ ↦ W p.2 * H p.2 (p.1 r) :=
    (hW.comp measurable_snd).mul (hHj.comp hpair)
  have hswap : ∫⁻ w in A, (∫⁻ s in Set.Ioi (0 : ℝ), W s * H s (w r)) ∂μ =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ w in A, W s * H s (w r) ∂μ :=
    lintegral_lintegral_swap (f := fun (w : ContinuousPath (Vec d)) (s : ℝ) ↦ W s * H s (w r)) hjoint.aemeasurable
  have hinner (s : ℝ) : ∫⁻ w in A, W s * H s (w r) ∂μ =
      W s * killedLintegral hd hγ ν m ω U (r + s.toNNReal) φ x := by
    rw [killedLintegral_add hd hγ ν m ω hU r s.toNNReal hφ x,
      killedLintegral_eq_setLIntegral hd hγ ν m ω hU, ← hHdef s]
    exact lintegral_const_mul (W s) (f := fun w : ContinuousPath (Vec d) ↦ H s (w r)) ((hH s).comp hev)
  simp only [← hHdef]
  exact (killedLintegral_eq_setLIntegral hd hγ ν m ω hU r _ x).trans
    (hswap.trans (lintegral_congr hinner))

/-- The discounted occupation of a path with a finite exit time, as a `[0,∞]`-valued integral. -/
private theorem ofReal_occupationIntegral {U : Set (Vec d)} (hU : IsOpen U) {lam : ℝ}
    (hlam : 0 ≤ lam) {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) {D : ℝ}
    (hFD : ∀ y, |F y| ≤ D) (w : ContinuousPath (Vec d)) (hw : ContinuousPath.exitTime U w ≠ ⊤) :
    ENNReal.ofReal (occupationIntegral U lam F w) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
        (Real.exp (-lam * t) * stoppedObservation U F t.toNNReal w) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hFD 0)
  have h0 (t : ℝ) : 0 ≤ Real.exp (-lam * t) * stoppedObservation U F t.toNNReal w := by
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold stoppedObservation
    split
    exacts [hF0 _, le_rfl]
  have hm : Measurable fun t : ℝ ↦ Real.exp (-lam * t) * stoppedObservation U F t.toNNReal w :=
    (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-lam * t)).mul
      ((measurable_stoppedObservation_joint hU hF).comp
        (measurable_const.prodMk measurable_real_toNNReal))
  have hzero (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ) \ Set.Ioc 0 (ContinuousPath.exitTime U w).toReal) :
      Real.exp (-lam * t) * stoppedObservation U F t.toNNReal w = 0 := by
    have h1 : (ContinuousPath.exitTime U w).toReal < t := by
      by_contra hn
      exact ht.2 ⟨ht.1, not_lt.1 hn⟩
    have h2 : ¬ ((t.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w) :=
      not_lt.2 ((ENNReal.ofReal_toReal hw).symm.le.trans (ENNReal.ofReal_le_ofReal h1.le))
    rw [stoppedObservation, ite_eq_right h2, mul_zero]
  have hint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam * t) * stoppedObservation U F t.toNNReal w) (Set.Ioi 0) := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Set.Ioc 0 (ContinuousPath.exitTime U w).toReal)
      ?_ measurableSet_Ioi hzero
    refine IntegrableOn.of_bound (C := D) (by simp) hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-lam * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hlam) ht.1.le)
    exact (mul_le_mul he (norm_stoppedObservation_le hD hFD _ w) (norm_nonneg _) zero_le_one).trans
      (one_mul D).le
  rw [occupationIntegral_eq_stoppedObservation, integral_Ici_eq_integral_Ioi]
  exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0)

/-- **The killed resolvent of a nonnegative Borel function.** For `ω ∈ Ω_♮`, `λ ≥ 0`, an axis cube
`U` and a bounded Borel `F ≥ 0` which vanishes off `U`, the resolvent `R_λ` of the cutoff field on
`U` maps the class of `F` to the class of a continuous `v ≥ 0` which vanishes off `U`, and
`v(x) = ∫_0^∞ e^{-λt} 𝔼^x_ω[F(X_t) 1_{t<T(U)}] dt` for `x ∈ U`. -/
theorem killed_resolvent_nonneg [NeZero d] {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 ≤ lam) {F : Vec d → ℝ}
    (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) {D : ℝ} (hFD : ∀ y, |F y| ≤ D)
    (hoff : ∀ y ∉ openCube z r, F y = 0) (f : ScalarL2 (openCube z r))
    (hf : f =ᵐ[volume.restrict (openCube z r)] F) :
    ∃ v : C(Vec d, ℝ), (∀ x ∉ openCube z r, v x = 0) ∧ (∀ x, 0 ≤ v x) ∧
      brownianViscousResolvent hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ z r ν
          hlam f =ᵐ[volume.restrict (openCube z r)] v ∧
      ∀ x ∈ openCube z r, ENNReal.ofReal (v x) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) *
          killedLintegral hd hγ ν m ω (openCube z r) t.toNNReal
            (fun y ↦ ENNReal.ofReal (F y)) x := by
  set j : OmegaReg d γ := ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩
  have hU : IsOpen (openCube z r) := (killed_openCube_domain z r).isOpen
  have hlaw : cutoffDiffusion hd hγ ν m ω = livePathLaw (viscousOnePointRegular hγ j ν hd) :=
    (((cutoffDiffusion_spec hd hγ ν m ω).1 hω).2 _ (livePathLaw_isViscousPathFamily hγ j ν hd)).symm
  let v := viscousCubeRep hγ j ν hd z hr lam hlam F hF hFD
  have hv0 := (viscousCubeRep_spec hγ j ν hd z hr lam hlam F hF hFD).1
  have hrep (x : Vec d) (hx : x ∈ openCube z r) :
      v x = ∫ w, occupationIntegral (openCube z r) lam F w
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure := by
    let := (viscousOnePointRegular hγ j ν hd).metricSpace
    let := (viscousOnePointRegular hγ j ν hd).completeSpace
    refine (viscousCubeRep_eq_compact_integral hγ j ν hd z hr lam hlam hF hFD hoff hx).trans ?_
    rw [hlaw, ← viscous_integral_occupationIntegral_map_liveEmbedding (openCube z r) lam F _
      livePath_measurableEmbedding]
    exact congrArg (fun μ ↦ ∫ w, occupationIntegral _ lam (onePointRealExtension F) w ∂μ)
      (livePathLaw_map_livePath (viscousOnePointRegular hγ j ν hd)
        (viscous_kernel_identification hγ j ν hd).1 x).symm
  have hocc0 (w : ContinuousPath (Vec d)) : 0 ≤ occupationIntegral (openCube z r) lam F w :=
    integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (hF0 _)
  refine ⟨v, hv0, fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ openCube z r
    · exact (hrep x hx).symm ▸ integral_nonneg hocc0
    · exact (hv0 x hx).ge
  · have hfb : MemLp f ∞ (volume.restrict (openCube z r)) :=
      MemLp.ae_eq hf.symm (memLp_top_of_bound hF.aestronglyMeasurable D (ae_of_all _ hFD))
    have hspec := ((killedResolventRep_spec hd hγ j z hr ν.2 hlam f hfb _).2 rfl).2
    have hR := congrArg (fun g : ScalarL2 (openCube z r) ↦ (g : Vec d → ℝ))
      (brownianViscousResolvent_apply hγ j z r ν hlam f)
    refine (Filter.EventuallyEq.of_eq hR).trans ?_
    filter_upwards [hspec, ae_restrict_mem hU.measurableSet] with y hy hyU
    exact (hy (subset_closure hyU)).trans (KBridge.viscousCubeRep_eq_killedResolventRep hd hγ j ν z
      hr hlam F hF hFD f hf hfb ⟨y, subset_closure hyU⟩).symm
  · have := (cutoffDiffusion hd hγ ν m ω x).2
    have hmean : ∫⁻ w, ContinuousPath.exitTime (openCube z r) w
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure < ⊤ := by
      rw [hlaw]
      exact viscous_lintegral_exitTime_lt_top hγ j ν hd z hr hx
    have hjoint : Measurable fun p : ContinuousPath (Vec d) × ℝ ↦ ENNReal.ofReal
        (Real.exp (-lam * p.2) * stoppedObservation (openCube z r) F p.2.toNNReal p.1) :=
      ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun p : ContinuousPath (Vec d) × ℝ ↦ Real.exp (-lam * p.2)).mul
          ((measurable_stoppedObservation_joint hU hF).comp
            (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))))
    rw [hrep x hx, ofReal_integral_eq_lintegral_ofReal
      (integrable_occupationIntegral hU hlam hF hFD hmean) (ae_of_all _ hocc0)]
    have hae := ae_lt_top (ContinuousPath.measurable_exitTime _ hU) hmean.ne
    rw [lintegral_congr_ae (hae.mono fun w hw ↦
      ofReal_occupationIntegral hU hlam hF hF0 hFD w hw.ne),
      lintegral_lintegral_swap hjoint.aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    refine Eq.trans ?_ (lintegral_const_mul _ (llmarkov_measurable_killedObs hU t.toNNReal
      (φ := fun y ↦ ENNReal.ofReal (F y)) (ENNReal.measurable_ofReal.comp hF)))
    refine lintegral_congr fun w ↦ ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine congrArg (_ * ·) ?_
    by_cases hw : (t.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) w
    · simp [stoppedObservation, Set.indicator, hw]
    · simp [stoppedObservation, Set.indicator, hw]

end LagrangianIntermittency.Statements
