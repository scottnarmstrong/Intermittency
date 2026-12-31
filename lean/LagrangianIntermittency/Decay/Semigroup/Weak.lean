module

public import LagrangianIntermittency.Decay.Semigroup.Average
public import AnomalousScaling.Frozen.Defs.coeffField
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import SpontaneousStochasticity.Resolvent.Weak
import AnomalousScaling.Exports.LagrangianP2Rot
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import SpontaneousStochasticity.Viscous.Exist.Compact
import SpontaneousStochasticity.Viscous.Exist.Euclidean
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Viscous.Exist.Transport
import SpontaneousStochasticity.Viscous.Kernel.Identification
import SpontaneousStochasticity.Viscous.Live.Process
import SpontaneousStochasticity.Viscous.Markov.Descent
import SpontaneousStochasticity.Viscous.Markov.Law
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The equation of the killed semigroup (Proposition 4.8, Step 1)

`sections/12-decay.tex:12-16`. For `ω ∈ Ω_♮`, an axis-parallel cube `U` and bounded Borel `F`, the
function `R^+_0 F = ∫_0^∞ P_s F ds` lies in `H¹₀(U)` and solves `−∇·a_m∇w = F` (`lldec1a_green`).
Since `R^+_0(−∂_t u(t)) = u(t)`, the time average `u(t)` of `Average.lean` lies in `H¹₀(U)` and
`∫_U ∇φ · a_m ∇u(t) = −∫_U φ ∂_t u(t)` for all `φ ∈ H¹₀(U)` and `t ≥ 0` (`e.decay.weak`,
`lldec1a_weak`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity DivergenceFormProcess.Form
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) (M : ABKModel d)
  {ω : ℤ → ShellField d} (z : Vec d) {r : ℝ} {ρ : ℝ → ℝ} {g : Vec d → ℝ} {C : ℝ}

/-- A path law with finite mean exit time from `U` has an integrable killed observable on the
product of path space with `(0, ∞)`. -/
private theorem lldec1a_integrable_prod {U : Set (Vec d)} (hU : IsOpen U)
    (μ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure μ]
    (hT : (∫⁻ w, ContinuousPath.exitTime U w ∂μ) < ⊤) {F : Vec d → ℝ} (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, ‖F y‖ ≤ D) :
    Integrable (fun p : ContinuousPath (Vec d) × ℝ ↦
      {w : ContinuousPath (Vec d) | (p.2.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ F (w p.2.toNNReal)) p.1) (μ.prod (volume.restrict (Set.Ioi 0))) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hFD 0)
  have hTm := ContinuousPath.measurable_exitTime (alpha := Vec d) U hU
  have htime : Measurable fun p : ContinuousPath (Vec d) × ℝ ↦ p.2.toNNReal :=
    measurable_real_toNNReal.comp measurable_snd
  have hm : Measurable fun p : ContinuousPath (Vec d) × ℝ ↦
      {w : ContinuousPath (Vec d) | (p.2.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ F (w p.2.toNNReal)) p.1 :=
    (hF.comp (ContinuousEval.continuous_eval.measurable.comp
      (measurable_fst.prodMk htime))).indicator
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp htime) (hTm.comp measurable_fst))
  have hfin : ∀ᵐ w ∂μ, ContinuousPath.exitTime U w < ⊤ := ae_lt_top hTm hT.ne
  have hbound (w : ContinuousPath (Vec d)) (hw : ContinuousPath.exitTime U w < ⊤) :
      ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖{w : ContinuousPath (Vec d) |
          (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
          (fun w ↦ F (w s.toNNReal)) w‖ ≤
        (Set.Ioo 0 (ContinuousPath.exitTime U w).toReal).indicator (fun _ ↦ D) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    by_cases h : (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w
    · rw [Set.indicator_of_mem (show w ∈ {w : ContinuousPath (Vec d) |
          (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w} from h),
        Set.indicator_of_mem (show s ∈ Set.Ioo 0 (ContinuousPath.exitTime U w).toReal from
          ⟨hs, (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt hs) hw.ne).1 h⟩)]
      exact hFD _
    · rw [Set.indicator_of_notMem (show w ∉ {w : ContinuousPath (Vec d) |
          (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U w} from h), norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hD) _
  have hmaj (a : ℝ) : Integrable ((Set.Ioo 0 a).indicator fun _ : ℝ ↦ D)
      (volume.restrict (Set.Ioi 0)) :=
    ((integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo).restrict
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [hfin] with w hw
    exact (hmaj _).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable (hbound w hw)
  · refine ((integrable_toReal_of_lintegral_ne_top hTm.aemeasurable hT.ne).mul_const D).mono'
      hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hfin] with w hw
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hmaj _)
      (hbound w hw)).trans ?_
    rw [setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ioi_self, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le ENNReal.toReal_nonneg, sub_zero]

/-- Finite mean exit time of the cutoff diffusion from an axis-parallel cube, for `ω ∈ Ω_♮`. -/
theorem lldec1a_mean_exit (ν : {v : ℝ // 0 < v}) (hω : ω ∈ OmegaReg d γ) (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z r) :
    (∫⁻ w, ContinuousPath.exitTime (openCube z r) w
      ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure) < ⊤ :=
  Viscous.viscous_mean_exit_finite ((cutoffDiffusion_spec hd hγ ν m ω).1 hω).1 z hr hx

/-- `s ↦ P_s F(x)` is integrable on `(0, ∞)`. -/
private theorem lldec1a_integrableOn_killed (ν : {v : ℝ // 0 < v}) (hω : ω ∈ OmegaReg d γ)
    (hr : 0 < r) {x : Vec d} (hx : x ∈ openCube z r) {F : Vec d → ℝ} (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, ‖F y‖ ≤ D) :
    IntegrableOn (fun s : ℝ ↦ killedIntegral hd hγ ν m ω (openCube z r) s.toNNReal F x)
      (Set.Ioi 0) := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  exact (lldec1a_integrable_prod (Viscous.viscousCube_domain z r).isOpen _
    (lldec1a_mean_exit hd hγ m z ν hω hr hx) hF hFD).integral_prod_right

/-- **The Green function of the killed diffusion**: for `ω ∈ Ω_♮`, an axis-parallel cube `U` and
bounded Borel `F`, `R^+_0 F = ∫_0^∞ P_s F ds` is in `H¹₀(U)` and solves `−∇·a_m∇w = F`. -/
theorem lldec1a_green (hω : ω ∈ OmegaReg d γ) (hr : 0 < r) {F : Vec d → ℝ} (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, ‖F y‖ ≤ D) :
    ∃ w : H10Function (openCube z r),
      (w.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x ↦
        ∫ s in Set.Ioi (0 : ℝ),
          killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) s.toNNReal F x) ∧
      IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (openCube z r) F w.toH1Function := by
  have : NeZero d := ⟨by omega⟩
  have hQ : IsOpen (openCube z r) := (Viscous.viscousCube_domain z r).isOpen
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let j : OmegaReg d γ := ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩
  have hL : IsViscousPathFamily hγ j ν (cutoffDiffusion hd hγ ν m ω) :=
    ((cutoffDiffusion_spec hd hγ ν m ω).1 hω).1
  set F' : Vec d → ℝ := (openCube z r).indicator F with hF'
  have hF'm : Measurable F' := hF.indicator hQ.measurableSet
  have hF'D (y : Vec d) : |F' y| ≤ D := (norm_indicator_le_norm_self F y).trans (hFD y)
  have hF'0 : ∀ y ∉ openCube z r, F' y = 0 := fun y hy ↦ Set.indicator_of_notMem hy F
  obtain ⟨-, u, huv, hu⟩ := Viscous.viscousCubeRep_spec hγ j ν hd z hr 0 le_rfl F' hF'm hF'D
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [huv, ae_restrict_mem hQ.measurableSet] with x hxv hx
    rw [hxv]
    have := (cutoffDiffusion hd hγ ν m ω x).2
    have hocc : Viscous.viscousCubeRep hγ j ν hd z hr 0 le_rfl F' hF'm hF'D x =
        ∫ w, Viscous.occupationIntegral (openCube z r) 0 F' w
          ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure := by
      let := (Viscous.viscousOnePointRegular hγ j ν hd).metricSpace
      let := (Viscous.viscousOnePointRegular hγ j ν hd).completeSpace
      have hmap : (Viscous.livePathLaw (Viscous.viscousOnePointRegular hγ j ν hd) x).toMeasure.map
            Viscous.livePath =
          Viscous.viscousOnePointProcess hγ j ν hd (x : OnePoint (Vec d)) :=
        Viscous.livePathLaw_map_livePath (Viscous.viscousOnePointRegular hγ j ν hd)
          (Viscous.viscous_kernel_identification hγ j ν hd).1 x
      rw [Viscous.viscousCubeRep_eq_compact_integral hγ j ν hd z hr 0 le_rfl hF'm hF'D hF'0 hx,
        Viscous.isViscousPathFamily_unique hd hL
          (Viscous.livePathLaw_isViscousPathFamily hγ j ν hd), ← hmap]
      exact Viscous.viscous_integral_occupationIntegral_map_liveEmbedding (openCube z r) 0 F' _
        Viscous.livePath_measurableEmbedding
    have hint := lldec1a_integrable_prod hQ (cutoffDiffusion hd hγ ν m ω x).toMeasure
      (lldec1a_mean_exit hd hγ m z ν hω hr hx) hF hFD
    rw [hocc]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_)) (integral_integral_swap hint)
    have hS : MeasurableSet {s : ℝ | 0 ≤ s ∧
        ENNReal.ofReal s < ContinuousPath.exitTime (openCube z r) w} :=
      measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    change ∫ s in {s : ℝ | 0 ≤ s ∧
        ENNReal.ofReal s < ContinuousPath.exitTime (openCube z r) w},
      Real.exp (-0 * s) * F' (w s.toNNReal) = _
    rw [← integral_indicator hS, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : ℝ)] with s hs0
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs)]
      by_cases hT : (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) w
      · have hmem := ContinuousPath.mem_of_lt_exitTime (openCube z r) w s.toNNReal hT
        rw [Set.indicator_of_mem (show s ∈ {s : ℝ | 0 ≤ s ∧
            ENNReal.ofReal s < ContinuousPath.exitTime (openCube z r) w} from ⟨hs.le, hT⟩),
          Set.indicator_of_mem (show w ∈ {w : ContinuousPath (Vec d) |
            (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) w} from hT)]
        simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, hF', Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (show s ∉ {s : ℝ | 0 ≤ s ∧
            ENNReal.ofReal s < ContinuousPath.exitTime (openCube z r) w} from fun h ↦ hT h.2),
          Set.indicator_of_notMem (show w ∉ {w : ContinuousPath (Vec d) |
            (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) w} from hT)]
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from hs),
        Set.indicator_of_notMem fun h ↦ hs0 (le_antisymm (not_lt.1 hs) h.1)]
  · obtain ⟨K, hK, hcoeff⟩ := coeffField_eq_anchoredStream_truncateShells hγ M.nu m (ω := ω) hω
    have hcf : (coeffField M.nu m ω).toFun =
        fun x ↦ (Viscous.viscousAnalyticData hγ j ν hd).a x + K := funext hcoeff
    rw [hcf]
    refine (Resolvent.killedWeak_add_skew_const hK).2
      (IsScalarForcedWeakSolution.congr_datum hu ?_)
    filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    rw [zero_mul, sub_zero, hF', Set.indicator_of_mem hx]

/-- **The equation of `u(t)`** (`e.decay.weak`, 12:13-16): for `ω ∈ Ω_♮`, an axis-parallel cube `U`
and `t ≥ 0`, `u(t) ∈ H¹₀(U)` and `∫_U ∇φ · a_m∇u(t) = −∫_U φ ∂_t u(t)` for all `φ ∈ H¹₀(U)`, where
`−∂_t u[ρ](t) = u[ρ'](t)`. -/
theorem lldec1a_weak (hω : ω ∈ OmegaReg d γ) (hr : 0 < r) (hρ : ContDiff ℝ 1 ρ)
    (hρc : HasCompactSupport ρ) (hρ0 : tsupport ρ ⊆ Set.Ioi 0) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ∃ w : H10Function (openCube z r),
      (w.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x ↦
        lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g t x) ∧
      IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (openCube z r)
        (fun x ↦ lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) (deriv ρ) g t x)
        w.toH1Function := by
  have hQ : IsOpen (openCube z r) := (Viscous.viscousCube_domain z r).isOpen
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  have hdc : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  have hdi : Integrable (deriv ρ) := hdc.integrable_of_hasCompactSupport hρc.deriv
  have hd0 : tsupport (deriv ρ) ⊆ Set.Ioi 0 := tsupport_deriv_subset.trans hρ0
  have hum {η : ℝ → ℝ} (hη : Measurable η) :
      Measurable fun x ↦ lldec1a_avg hd hγ ν m ω (openCube z r) η g t x :=
    (lldec1a_measurable_avg hd hγ ν m ω hη hQ hg).comp measurable_prodMk_left
  obtain ⟨w, hw, hweak⟩ := lldec1a_green hd hγ m M z hω hr (hum hdc.measurable)
    (lldec1a_norm_avg_le hd hγ ν m ω hdi hC t)
  refine ⟨w, ?_, hweak⟩
  filter_upwards [hw, ae_restrict_mem hQ.measurableSet] with x hxw hx
  rw [hxw]
  -- `s ↦ u[η](t + s, x) = P_s u[η](t)(x)` is integrable on `(0, ∞)`
  have hshift {η : ℝ → ℝ} (hηm : Measurable η) (hηi : Integrable η)
      (hη0 : tsupport η ⊆ Set.Ioi 0) :
      (∀ s ∈ Set.Ioi (0 : ℝ), killedIntegral hd hγ ν m ω (openCube z r) s.toNNReal
          (fun y ↦ lldec1a_avg hd hγ ν m ω (openCube z r) η g t y) x =
          lldec1a_avg hd hγ ν m ω (openCube z r) η g (t + s) x) ∧
        IntegrableOn (fun s ↦ lldec1a_avg hd hγ ν m ω (openCube z r) η g (t + s) x)
          (Set.Ioi 0) := by
    have e : ∀ s ∈ Set.Ioi (0 : ℝ), killedIntegral hd hγ ν m ω (openCube z r) s.toNNReal
        (fun y ↦ lldec1a_avg hd hγ ν m ω (openCube z r) η g t y) x =
        lldec1a_avg hd hγ ν m ω (openCube z r) η g (t + s) x := fun s hs ↦ by
      rw [lldec1a_killed_avg hd hγ ν m ω hηi hη0 hQ hg hC ht s.toNNReal x,
        Real.coe_toNNReal s (le_of_lt hs)]
    exact ⟨e, (lldec1a_integrableOn_killed hd hγ m z ν hω hr hx (hum hηm)
      (lldec1a_norm_avg_le hd hγ ν m ω hηi hC t)).congr_fun e measurableSet_Ioi⟩
  have h0 := hshift hρ.continuous.measurable (hρ.continuous.integrable_of_hasCompactSupport hρc)
    hρ0
  have h1 := hshift hdc.measurable hdi hd0
  have hder (s : ℝ) : HasDerivAt
      (fun s ↦ lldec1a_avg hd hγ ν m ω (openCube z r) ρ g (t + s) x)
      (-lldec1a_avg hd hγ ν m ω (openCube z r) (deriv ρ) g (t + s) x) s :=
    (lldec1a_hasDerivAt_avg hd hγ ν m ω hρ hρc hQ hg hC (t + s) x).comp_const_add t s
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := (0 : ℝ))
    (fun s _ ↦ hder s) h1.2.neg h0.2
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun s _ ↦ hder s) h1.2.neg
    hlim
  rw [integral_neg, zero_sub, neg_inj, add_zero] at key
  rw [setIntegral_congr_fun measurableSet_Ioi h1.1, key]

end LagrangianIntermittency.Decay
