module

public import SpontaneousStochasticity.Invariance.Exhaustion
public import SpontaneousStochasticity.Interfaces.Invariance
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Lebesgue invariance of the viscous path transitions -/

public section

namespace SpontaneousStochasticity.Invariance

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Resolvent Set Viscous
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

variable {d : ℕ}

private noncomputable def diss_cutoff (n : ℕ) : Vec d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (max 0 ((n : ℝ) + 1 - ‖x‖)), by fun_prop⟩ 1 fun x y => by
      rw [Real.dist_eq]
      change |min 1 (max 0 ((n : ℝ) + 1 - ‖x‖)) - min 1 (max 0 ((n : ℝ) + 1 - ‖y‖))| ≤ 1
      apply abs_le.mpr
      constructor <;> linarith only [
        min_le_left (1 : ℝ) (max 0 ((n : ℝ) + 1 - ‖x‖)),
        min_le_left (1 : ℝ) (max 0 ((n : ℝ) + 1 - ‖y‖)),
        le_min (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 0 ((n : ℝ) + 1 - ‖x‖)),
        le_min (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 0 ((n : ℝ) + 1 - ‖y‖))]

private theorem diss_cutoff_bounds (n : ℕ) (x : Vec d) :
    0 ≤ diss_cutoff n x ∧ diss_cutoff n x ≤ 1 := by
  change 0 ≤ min 1 (max 0 _) ∧ min 1 (max 0 _) ≤ _
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem diss_cutoff_compact (n : ℕ) : HasCompactSupport (diss_cutoff (d := d) n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec d) ((n : ℝ) + 1))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hn
  have hn' : (n : ℝ) + 1 - ‖x‖ ≤ 0 := sub_nonpos.mpr (le_of_not_ge hn)
  apply hx
  change min 1 (max 0 _) = 0
  rw [max_eq_left hn', min_eq_right zero_le_one]

private theorem diss_cutoff_monotone (x : Vec d) : Monotone fun n => diss_cutoff n x := by
  intro m n hmn
  change min 1 (max 0 ((m : ℝ) + 1 - ‖x‖)) ≤ min 1 (max 0 ((n : ℝ) + 1 - ‖x‖))
  exact min_le_min le_rfl (max_le_max le_rfl (by
    have h : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    linarith only [h]))

private theorem diss_cutoff_eq_one {n : ℕ} {x : Vec d} (hx : ‖x‖ ≤ (n : ℝ)) :
    diss_cutoff n x = 1 := by
  change min 1 (max 0 _) = 1
  exact min_eq_left ((by linarith only [hx] : 1 ≤ (n : ℝ) + 1 - ‖x‖).trans (le_max_right _ _))

private theorem diss_cutoff_eventually_one (x : Vec d) :
    ∀ᶠ n in atTop, diss_cutoff n x = 1 :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖).mono (fun _ hn => diss_cutoff_eq_one hn)

private theorem measurable_diss_observation {L : Vec d → PathLaw d} (hL : Measurable L)
    (t : ℝ≥0) (f : Vec d →ᵇ ℝ) :
    Measurable (fun x => ∫ w, f (w t) ∂(L x).toMeasure) := by
  simpa only [Function.comp_def, diss_path_transition_top] using
    (measurable_dissipation_path_transition L hL ⊤ f).comp
      (measurable_const.prodMk measurable_id : Measurable (fun x : Vec d => (t, x)))

private theorem diss_integrable_observation (P : PathLaw d) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) :
    Integrable (fun w : ContinuousPath (Vec d) => f (w t)) P.toMeasure :=
  (integrable_const ‖f‖).mono'
    (f.continuous.comp (ContinuousPath.continuous_eval t)).aestronglyMeasurable
    (ae_of_all _ fun w => f.norm_coe_le_norm (w t))

private theorem diss_norm_observation_le (P : PathLaw d) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) :
    ‖∫ w, f (w t) ∂P.toMeasure‖ ≤ ‖f‖ := by
  simpa only [integral_const, probReal_univ, one_smul] using
    norm_integral_le_of_norm_le (integrable_const (μ := P.toMeasure) ‖f‖)
      (ae_of_all _ fun w : ContinuousPath (Vec d) => f.norm_coe_le_norm (w t))

private theorem diss_cutoff_observation_tendsto (P : PathLaw d) (t : ℝ≥0) :
    Tendsto (fun n => ∫ w, diss_cutoff n (w t) ∂P.toMeasure) atTop (𝓝 1) := by
  have he : (∫ _ : ContinuousPath (Vec d), (1 : ℝ) ∂P.toMeasure) = 1 := by simp
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => ((diss_cutoff n).continuous.comp
      (ContinuousPath.continuous_eval t)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine ae_of_all _ fun w => ?_
    have h := diss_cutoff_bounds n (w t)
    exact (abs_of_nonneg h.1).trans_le h.2
  · exact ae_of_all _ fun w => (tendsto_const_nhds (x := (1 : ℝ))).congr'
      ((diss_cutoff_eventually_one (w t)).mono (fun _ h => h.symm))

private theorem diss_viscous_compact_lintegral (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (t : ℝ≥0) (f : Vec d →ᵇ ℝ)
    (hf : HasCompactSupport f) (hnn : ∀ x, 0 ≤ f x) :
    let L := livePathLawFor hd hg j nu
    (∫⁻ x, ENNReal.ofReal (∫ w, f (w t) ∂(L x).toMeasure)) = ∫⁻ x, ENNReal.ofReal (f x) := by
  dsimp only
  let L := livePathLawFor hd hg j nu
  let L' := livePathLawFor hd hg (killedNegateSample j) nu
  obtain ⟨_, hL⟩ := (livePathLawFor_isViscousPathFamily hd hg j nu).1
  obtain ⟨_, hL'⟩ := (livePathLawFor_isViscousPathFamily hd hg (killedNegateSample j) nu).1
  let P (x : Vec d) := ∫ w, f (w t) ∂(L x).toMeasure
  let Q (n : ℕ) (x : Vec d) := ∫ w, diss_cutoff n (w t) ∂(L' x).toMeasure
  have hP : Measurable P := measurable_diss_observation hL.1 t f
  have hQ (n : ℕ) : Measurable (Q n) := measurable_diss_observation hL'.1 t (diss_cutoff n)
  have hPnn (x : Vec d) : 0 ≤ P x := integral_nonneg (fun _ => hnn _)
  have hQnn (n : ℕ) (x : Vec d) : 0 ≤ Q n x := integral_nonneg
    (fun w => (diss_cutoff_bounds n (w t)).1)
  have hQmono (x : Vec d) : Monotone (fun n => Q n x) := by
    intro m n hmn
    exact integral_mono (diss_integrable_observation (L' x) t (diss_cutoff m))
      (diss_integrable_observation (L' x) t (diss_cutoff n))
      (fun w => diss_cutoff_monotone (w t) hmn)
  let A (n : ℕ) (x : Vec d) := ENNReal.ofReal (diss_cutoff n x * P x)
  let B (n : ℕ) (x : Vec d) := ENNReal.ofReal (f x * Q n x)
  have hAmono : Monotone A := fun _ _ h x => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (diss_cutoff_monotone x h) (hPnn x))
  have hBmono : Monotone B := fun _ _ h x => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hQmono x h) (hnn x))
  have hAi (n : ℕ) : Integrable (fun x => diss_cutoff n x * P x) := by
    refine (((diss_cutoff n).continuous.integrable_of_hasCompactSupport
      (diss_cutoff_compact n)).norm.mul_const ‖f‖).mono'
      ((diss_cutoff n).continuous.measurable.mul hP).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (diss_norm_observation_le (L x) t f) (norm_nonneg _)
  have hBi (n : ℕ) : Integrable (fun x => f x * Q n x) := by
    refine ((f.continuous.integrable_of_hasCompactSupport hf).norm.mul_const ‖diss_cutoff (d := d) n‖
      ).mono' (f.continuous.measurable.mul (hQ n)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (diss_norm_observation_le (L' x) t (diss_cutoff n)) (norm_nonneg _)
  have hInt (n : ℕ) : (∫⁻ x, A n x) = ∫⁻ x, B n x := by
    unfold A B
    rw [← ofReal_integral_eq_lintegral_ofReal (hAi n)
        (ae_of_all _ fun x => mul_nonneg (diss_cutoff_bounds n x).1 (hPnn x)),
      ← ofReal_integral_eq_lintegral_ofReal (hBi n)
        (ae_of_all _ fun x => mul_nonneg (hnn x) (hQnn n x))]
    exact congrArg ENNReal.ofReal (diss_viscous_duality_compact_pairing hd hg j nu t f (diss_cutoff n)
      hf (diss_cutoff_compact n))
  have hAs (x : Vec d) : (⨆ n, A n x) = ENNReal.ofReal (P x) := by
    apply iSup_eq_of_tendsto (fun _ _ h => hAmono h x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [diss_cutoff_eventually_one x] with n hn
    simp only [A, hn, one_mul]
  have hBs (x : Vec d) : (⨆ n, B n x) = ENNReal.ofReal (f x) := by
    apply iSup_eq_of_tendsto (fun _ _ h => hBmono h x)
    simpa only [B, Function.comp_def, mul_one] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (diss_cutoff_observation_tendsto (L' x) t) :
        Tendsto (fun n => f x * Q n x) atTop (𝓝 (f x * 1)))
  calc
    (∫⁻ x, ENNReal.ofReal (P x)) = ∫⁻ x, ⨆ n, A n x :=
      lintegral_congr (fun x => (hAs x).symm)
    _ = ⨆ n, ∫⁻ x, A n x :=
      lintegral_iSup (fun n => ((diss_cutoff n).continuous.measurable.mul hP).ennreal_ofReal) hAmono
    _ = ⨆ n, ∫⁻ x, B n x := congrArg iSup (funext hInt)
    _ = ∫⁻ x, ⨆ n, B n x :=
      (lintegral_iSup (fun n => (f.continuous.measurable.mul (hQ n)).ennreal_ofReal) hBmono).symm
    _ = ∫⁻ x, ENNReal.ofReal (f x) := lintegral_congr hBs

private theorem diss_viscous_transition_measure (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (t : ℝ≥0) :
    (volume : Measure (Vec d)).bind
      (fun x => (livePathLawFor hd hg j nu x).toMeasure.map (ContinuousPath.eval t)) = volume := by
  let L := livePathLawFor hd hg j nu
  obtain ⟨_, hL⟩ := (livePathLawFor_isViscousPathFamily hd hg j nu).1
  let M := (volume : Measure (Vec d)).bind (fun x => (L x).toMeasure.map (ContinuousPath.eval t))
  have he := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hkernel : Measurable (fun x => (L x).toMeasure.map (ContinuousPath.eval t)) :=
    (Measure.measurable_map _ he).comp (measurable_subtype_coe.comp hL.1)
  have hM (f : Vec d → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ x, f x ∂M = ∫⁻ x, ∫⁻ w, f (w t) ∂(L x).toMeasure := by
    rw [Measure.lintegral_bind hkernel.aemeasurable hf.aemeasurable]
    apply lintegral_congr
    exact fun x => lintegral_map hf he
  have hC (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) (hnn : ∀ x, 0 ≤ f x) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂M) = ∫⁻ x, ENNReal.ofReal (f x) := by
    rw [hM _ f.continuous.measurable.ennreal_ofReal]
    refine (lintegral_congr fun x => (ofReal_integral_eq_lintegral_ofReal
      (diss_integrable_observation (L x) t f) (ae_of_all _ fun w => hnn (w t))).symm).trans ?_
    exact diss_viscous_compact_lintegral hd hg j nu t f hf hnn
  let : IsFiniteMeasureOnCompacts M := by
    constructor
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec d)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    have hab (x : Vec d) : K.indicator (fun _ => (1 : ℝ≥0∞)) x ≤
        ENNReal.ofReal (diss_cutoff n x) := by
      by_cases hx : x ∈ K
      · have hxR : ‖x‖ < R := by
          simpa only [Metric.mem_ball, dist_zero_right] using hR hx
        rw [indicator_of_mem hx, diss_cutoff_eq_one (hxR.le.trans hn), ENNReal.ofReal_one]
      · rw [indicator_of_notMem hx]
        exact bot_le
    calc
      M K = ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) x ∂M := by
        rw [lintegral_indicator hK.measurableSet]; simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (diss_cutoff n x) ∂M := lintegral_mono hab
      _ = ∫⁻ x, ENNReal.ofReal (diss_cutoff n x) :=
        hC (diss_cutoff n) (diss_cutoff_compact n) (fun x => (diss_cutoff_bounds n x).1)
      _ < ⊤ := (lintegral_ofReal_le_lintegral_enorm _).trans_lt
        ((diss_cutoff n).continuous.integrable_of_hasCompactSupport (diss_cutoff_compact n)).2
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  let g : C_c(Vec d, ℝ) := f.toReal
  let gB := g.toBoundedContinuousFunction
  have hn (x : Vec d) : 0 ≤ g x := f.toReal_nonneg x
  have h : (∫⁻ x, ENNReal.ofReal (g x) ∂M) = ∫⁻ x, ENNReal.ofReal (g x) :=
    hC gB g.hasCompactSupport hn
  rw [← ofReal_integral_eq_lintegral_ofReal (μ := M) g.integrable (ae_of_all _ hn),
    ← ofReal_integral_eq_lintegral_ofReal (μ := volume) g.integrable (ae_of_all _ hn)] at h
  have hh := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) (integral_nonneg hn)).mp h
  change (∫ x, (f x : ℝ) ∂M) = ∫ x, (f x : ℝ)
  simpa only [g, CompactlySupportedContinuousMap.toReal_apply] using hh

/-- Borel Lebesgue invariance for every regular stream and every positive viscosity. -/
theorem diss_viscous_lebesgue_invariance (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) : Interfaces.Invariance.hasDissipationLebesgueInvariance
      (livePathLawFor hd hg j nu) := by
  intro t f hf
  let L := livePathLawFor hd hg j nu
  obtain ⟨_, hL⟩ := (livePathLawFor_isViscousPathFamily hd hg j nu).1
  have he := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hkernel : Measurable (fun x => (L x).toMeasure.map (ContinuousPath.eval t)) :=
    (Measure.measurable_map _ he).comp (measurable_subtype_coe.comp hL.1)
  calc
    (∫⁻ x, ∫⁻ w, f (w t) ∂(L x).toMeasure) =
        ∫⁻ x, ∫⁻ y, f y ∂((L x).toMeasure.map (ContinuousPath.eval t)) :=
      lintegral_congr (fun x => (lintegral_map hf he).symm)
    _ = ∫⁻ y, f y ∂((volume : Measure (Vec d)).bind
      (fun x => (L x).toMeasure.map (ContinuousPath.eval t))) :=
      (Measure.lintegral_bind hkernel.aemeasurable hf.aemeasurable).symm
    _ = ∫⁻ y, f y := by rw [diss_viscous_transition_measure hd hg j nu t]

/-- Viscous duality and preservation of the integral of each compactly supported continuous
datum, with integrability of its expectation (sections/11-dissipation.tex:25–31). -/
theorem diss_viscous_duality (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (t : ℝ≥0) (f g : Vec d →ᵇ ℝ)
    (hf : HasCompactSupport f) (hg' : HasCompactSupport g) :
    let L := livePathLawFor hd hg j nu
    let L' := livePathLawFor hd hg (killedNegateSample j) nu
    let Pf (x : Vec d) := ∫ w, f (w t) ∂(L x).toMeasure
    Integrable Pf volume ∧
      (∫ x, g x * Pf x) = (∫ x, f x * ∫ w, g (w t) ∂(L' x).toMeasure) ∧
      (∫ x, Pf x) = ∫ x, f x := by
  dsimp only
  let L := livePathLawFor hd hg j nu
  obtain ⟨K, hK⟩ := (livePathLawFor_isViscousPathFamily hd hg j nu).1
  have hk : (K t ∘ₘ (volume : Measure (Vec d))) = volume := by
    rw [← funext (hK.2.2.2.1 t)]
    exact diss_viscous_transition_measure hd hg j nu t
  have heq (x : Vec d) : (∫ w, f (w t) ∂(L x).toMeasure) = ∫ y, f y ∂K t x := by
    rw [← hK.2.2.2.1 t x]
    exact (integral_map (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable.aemeasurable
      f.continuous.aestronglyMeasurable).symm
  have hfVol : Integrable (f : Vec d → ℝ) volume :=
    f.continuous.integrable_of_hasCompactSupport hf
  have hI : Integrable (f : Vec d → ℝ) (K t ∘ₘ volume) := by
    rw [hk]
    exact hfVol
  refine ⟨?_, diss_viscous_duality_compact_pairing hd hg j nu t f g hf hg', ?_⟩
  · refine (Measure.integrable_integral_norm_of_integrable_comp hI).mono'
      (measurable_diss_observation hK.1 t f).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => (congrArg norm (heq x)).le.trans (norm_integral_le_integral_norm _)
  · have hi := Kernel.integral_comp (η := K t) (κ := Kernel.const Unit volume) (a := ())
      (show Integrable (f : Vec d → ℝ) ((K t ∘ₖ Kernel.const Unit volume) ()) from hI)
    calc
      (∫ x, ∫ w, f (w t) ∂(L x).toMeasure) = ∫ x, ∫ y, f y ∂K t x :=
        integral_congr_ae (ae_of_all _ heq)
      _ = ∫ x, f x ∂(K t ∘ₘ volume) := hi.symm
      _ = ∫ x, f x := by rw [hk]

end SpontaneousStochasticity.Invariance
