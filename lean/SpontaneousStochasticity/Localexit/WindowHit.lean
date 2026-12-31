module

public import SpontaneousStochasticity.Localexit.GoodCube
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Viscous.Stopped.OccupationSplit
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral
import MarkovProcess.Path.ExitTimeShift

/-! # The occupation estimate implies a hit in the prescribed time window -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization MarkovProcess MeasureTheory Set SpontaneousStochasticity.Viscous
open DivergenceFormProcess.StoppedDirichlet
open scoped ENNReal NNReal BoundedContinuousFunction

variable {d : ℕ}

private theorem localexit_extend_nonneg {Q : Set (Vec d)} {f : Q →ᵇ ℝ}
    (h : ∀ x, 0 ≤ f x) (x : Vec d) : 0 ≤ extendCubeDatum Q f x := by
  by_cases hx : x ∈ Q
  · rw [extendCubeDatum_apply, dite_eq_left hx]
    exact h _
  · rw [extendCubeDatum_apply, dite_eq_right hx]

private theorem localexit_extend_le_one {Q : Set (Vec d)} {f : Q →ᵇ ℝ}
    (h : ∀ x, f x ≤ 1) (x : Vec d) : extendCubeDatum Q f x ≤ 1 := by
  by_cases hx : x ∈ Q
  · rw [extendCubeDatum_apply, dite_eq_left hx]
    exact h _
  · rw [extendCubeDatum_apply, dite_eq_right hx]
    exact zero_le_one

private theorem localexit_occupation_le_exit {y : Vec d} {f : openCube y 1 →ᵇ ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {L : Vec d → PathLaw d}
    {x : Vec d} (hmean : (∫⁻ w, ContinuousPath.exitTime (openCube y 1) w ∂(L x).toMeasure) < ⊤) :
    (∫ w, cubeOccupation (openCube y 1) 0 f w ∂(L x).toMeasure) ≤
      ∫ w, (ContinuousPath.exitTime (openCube y 1) w).toReal ∂(L x).toMeasure := by
  let Q := openCube y 1
  let μ := (L x).toMeasure
  have hτ := ContinuousPath.measurable_exitTime Q (viscousCube_domain y 1).isOpen
  apply integral_mono_ae
    (integrable_occupationIntegral (viscousCube_domain y 1).isOpen le_rfl
      (measurable_extendCubeDatum y 1 f) (abs_extendCubeDatum_le_norm y 1 f) hmean)
    (integrable_toReal_of_lintegral_ne_top hτ.aemeasurable hmean.ne)
  filter_upwards [ae_lt_top (μ := μ) hτ hmean.ne] with w hw
  change occupationIntegral Q 0 (extendCubeDatum Q f) w ≤ _
  rw [occupationIntegral]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  have hS : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w} =
      Ico 0 (ContinuousPath.exitTime Q w).toReal := by
    ext t
    exact and_congr_right (fun ht => ENNReal.ofReal_lt_iff_lt_toReal ht hw.ne)
  rw [hS]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).le.trans
    ((norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (C := 1)
      (f := fun t => extendCubeDatum Q f (w (Real.toNNReal t))) measure_Ico_lt_top fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (localexit_extend_nonneg hf0 _)]
      exact localexit_extend_le_one hf1 _).trans (by
        rw [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          one_mul])))

private theorem localexit_stopped_le {y : Vec d} {f : openCube y 1 →ᵇ ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (a : ℝ≥0)
    (w : ContinuousPath (Vec d)) : cubeStoppedIntegral (openCube y 1) a f w ≤ (a : ℝ) := by
  rw [cubeStoppedIntegral_eq_interval, intervalIntegral.integral_of_le NNReal.zero_le_coe]
  apply (le_abs_self _).trans ((Real.norm_eq_abs _).le.trans ?_)
  refine (norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (C := 1)
    (f := fun s => extendCubeDatum (openCube y 1) f (w (Real.toNNReal s))) measure_Ioc_lt_top fun s _ => ?_).trans ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (localexit_extend_nonneg hf0 _)]
    exact localexit_extend_le_one hf1 _
  · rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal NNReal.zero_le_coe, one_mul]
    exact ContinuousPath.exitTimeTrunc_le _ _ _

private theorem localexit_stopped_diff_le {y : Vec d} {f : openCube y 1 →ᵇ ℝ}
    {F : Set (Vec d)} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hF : ∀ x : openCube y 1, (x : Vec d) ∉ F → f x = 0)
    {a b : ℝ≥0} (hab : a ≤ b) (w : ContinuousPath (Vec d)) :
    cubeStoppedIntegral (openCube y 1) b f w - cubeStoppedIntegral (openCube y 1) a f w ≤
      (goodCubeWindowEvent a b (openCube y 1) F).indicator (fun _ => (b : ℝ)) w := by
  let Q := openCube y 1
  let A := ContinuousPath.exitTimeTrunc Q a w
  let B := ContinuousPath.exitTimeTrunc Q b w
  let g (s : ℝ) := extendCubeDatum Q f (w (Real.toNNReal s))
  have hB : B ≤ b := ContinuousPath.exitTimeTrunc_le Q b w
  have hAB : A ≤ B := by
    apply ENNReal.coe_le_coe.mp
    rw [ContinuousPath.coe_exitTimeTrunc_ennreal, ContinuousPath.coe_exitTimeTrunc_ennreal]
    exact min_le_min le_rfl (ENNReal.coe_le_coe.mpr hab)
  have hgm : Measurable g := (measurable_extendCubeDatum y 1 f).comp
    (w.continuous.measurable.comp measurable_real_toNNReal)
  have hgi (l r : ℝ) : IntervalIntegrable g volume l r :=
    intervalIntegrable_iff.mpr (IntegrableOn.of_bound (C := 1) measure_Ioc_lt_top
      hgm.aestronglyMeasurable (ae_of_all _ fun s => by
        rw [show ‖g s‖ = |g s| from Real.norm_eq_abs _, abs_of_nonneg (localexit_extend_nonneg hf0 _)]
        exact localexit_extend_le_one hf1 _))
  rw [cubeStoppedIntegral_eq_interval, cubeStoppedIntegral_eq_interval]
  change (∫ s in (0 : ℝ)..(B : ℝ), g s) - (∫ s in (0 : ℝ)..(A : ℝ), g s) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 0 A) (hgi A B),
    add_sub_cancel_left, intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hAB),
    ← integral_Ico_eq_integral_Ioc]
  by_cases hw : w ∈ goodCubeWindowEvent a b Q F
  · rw [indicator_of_mem hw]
    apply (le_abs_self _).trans ((Real.norm_eq_abs _).le.trans ?_)
    refine (norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) (C := 1)
      (f := g) measure_Ico_lt_top
      fun s _ => ?_).trans ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (localexit_extend_nonneg hf0 _)]
      exact localexit_extend_le_one hf1 _
    · rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hAB)),
        one_mul]
      exact (sub_le_self _ A.2).trans (NNReal.coe_le_coe.mpr hB)
  · rw [indicator_of_notMem hw]
    have hzero : (∫ s in Ico (A : ℝ) (B : ℝ), g s) = 0 := by
      suffices (∫ s in Ico (A : ℝ) (B : ℝ), g s) = ∫ _ in Ico (A : ℝ) (B : ℝ),
          (0 : ℝ) by simpa only [integral_zero] using this
      apply setIntegral_congr_fun measurableSet_Ico
      intro s hs
      have hs0 : 0 ≤ s := A.2.trans hs.1
      have hsB : (Real.toNNReal s : ℝ≥0∞) < (B : ℝ≥0∞) := by
        exact (ENNReal.ofReal_lt_iff_lt_toReal hs0 ENNReal.coe_ne_top).mpr hs.2
      have hsτ : (Real.toNNReal s : ℝ≥0∞) < ContinuousPath.exitTime Q w := by
        rw [ContinuousPath.coe_exitTimeTrunc_ennreal] at hsB
        exact hsB.trans_le (min_le_left _ _)
      have hsQ := ContinuousPath.mem_of_lt_exitTime _ _ _ hsτ
      have has : a ≤ Real.toNNReal s := by
        by_contra! h
        have hlt : (Real.toNNReal s : ℝ≥0∞) < (A : ℝ≥0∞) := by
          rw [ContinuousPath.coe_exitTimeTrunc_ennreal]
          exact lt_min hsτ (ENNReal.coe_lt_coe.mpr h)
        have hre := (ENNReal.ofReal_lt_iff_lt_toReal hs0 ENNReal.coe_ne_top).mp hlt
        exact (not_lt_of_ge hs.1) hre
      have hsb := (ENNReal.coe_lt_coe.mp hsB).le.trans hB
      exact show extendCubeDatum Q f (w (Real.toNNReal s)) = 0 from by
        rw [extendCubeDatum_apply, dite_eq_left hsQ]
        exact hF ⟨_, hsQ⟩ (fun h => hw
          ⟨(goodCubeFirstVisit_le_of_mem has h).trans (ENNReal.coe_le_coe.mpr hsb),
            (goodCubeFirstVisit_le_of_mem has h).trans_lt hsτ⟩)
    exact hzero.le

private theorem localexit_survival_measureReal_le {y : Vec d} {L : Vec d → PathLaw d} {x : Vec d}
    (b : ℝ≥0) (hb : 0 < (b : ℝ)) (hmean :
      (∫⁻ w, ContinuousPath.exitTime (openCube y 1) w ∂(L x).toMeasure) < ⊤) :
    (L x).toMeasure.real {w | (b : ℝ≥0∞) < ContinuousPath.exitTime (openCube y 1) w} ≤
      (∫ w, (ContinuousPath.exitTime (openCube y 1) w).toReal ∂(L x).toMeasure) / b := by
  let μ := (L x).toMeasure
  let Q := openCube y 1
  let S := {w : ContinuousPath (Vec d) | (b : ℝ≥0∞) < ContinuousPath.exitTime Q w}
  have hτ := ContinuousPath.measurable_exitTime Q (viscousCube_domain y 1).isOpen
  have hS : MeasurableSet S := measurableSet_lt measurable_const hτ
  apply (le_div_iff₀ hb).mpr
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hS]
  apply integral_mono_ae ((integrable_const _).indicator hS)
    (integrable_toReal_of_lintegral_ne_top hτ.aemeasurable hmean.ne)
  filter_upwards [ae_lt_top (μ := μ) hτ hmean.ne] with w hw
  by_cases hs : w ∈ S
  · rw [indicator_of_mem hs]
    exact ENNReal.toReal_mono hw.ne hs.le
  · rw [indicator_of_notMem hs]
    exact ENNReal.toReal_nonneg

private theorem localexit_expected_after_le {y : Vec d} {f : openCube y 1 →ᵇ ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {L : Vec d → PathLaw d}
    {K : SubMarkovKernelSemigroup (Vec d)} (hM : IsStrongMarkovPathFamily L K)
    {x : Vec d} (b : ℝ≥0) (B : ℝ) (hfinite : ∀ z ∈ openCube y 1,
      (∫⁻ w, ContinuousPath.exitTime (openCube y 1) w ∂(L z).toMeasure) < ⊤)
    (hx : x ∈ openCube y 1) (hB : ∀ z ∈ openCube y 1,
      (∫ w, (ContinuousPath.exitTime (openCube y 1) w).toReal ∂(L z).toMeasure) ≤ B) :
    (∫ w, cubeOccupation (openCube y 1) 0 f w ∂(L x).toMeasure) -
        (∫ w, cubeStoppedIntegral (openCube y 1) b f w ∂(L x).toMeasure) ≤
      (L x).toMeasure.real (survivalEvent (openCube y 1) b) * B := by
  let Q := openCube y 1
  let μ := (L x).toMeasure
  let S := survivalEvent Q b
  let F := cubeOccupation Q 0 f
  let G := cubeStoppedIntegral Q b f
  let R := S.indicator (fun w => F (ContinuousPath.shift b w))
  have hQ : IsOpen Q := (viscousCube_domain y 1).isOpen
  have hS : MeasurableSet S := measurableSet_survivalEvent hQ b
  have hF := integrable_occupationIntegral hQ le_rfl (measurable_extendCubeDatum y 1 f)
    (abs_extendCubeDatum_le_norm y 1 f) (hfinite x hx)
  have hG := integrable_viscous_cubeStoppedIntegral y 1 b f μ
  have hfin := ae_lt_top (ContinuousPath.measurable_exitTime Q hQ) (hfinite x hx).ne
  have hsplit : F =ᵐ[μ] fun w => G w + R w := by
    filter_upwards [hfin] with w hw
    exact cubeOccupation_zero_split y 1 b f w hw.ne
  have hR : Integrable R μ := by
    refine (hF.sub hG).congr ?_
    filter_upwards [hsplit] with w hw
    exact sub_eq_iff_eq_add'.mpr hw
  change (∫ w, F w ∂μ) - (∫ w, G w ∂μ) ≤ μ.real S * B
  rw [integral_congr_ae hsplit, integral_add hG hR, add_sub_cancel_left]
  change (∫ w, S.indicator (fun w => F (ContinuousPath.shift b w)) w ∂μ) ≤ _
  rw [integral_indicator hS, setIntegral_viscous_restart hM x b S
    (measurableSet_survivalEvent_canonicalFiltration hQ b)
    (measurable_viscous_occupationIntegral_zero hQ (measurable_extendCubeDatum y 1 f))
    (integrable_indicator_iff hS |>.mp hR), ← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun w => integral_nonneg fun v =>
      integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (localexit_extend_nonneg hf0 _)
  · exact integrable_const _
  · refine (ae_restrict_iff' hS).mpr (ae_of_all _ fun w hw => ?_)
    have hz := ContinuousPath.mem_of_lt_exitTime Q w b hw
    exact (localexit_occupation_le_exit hf0 hf1 (hfinite _ hz)).trans (hB _ hz)

/-- From the two occupation inequalities, subtract the contributions before
`(a₁/4)/D` and after `(1/a₁)/D`, and bound the remaining occupation by
the window length bound times the indicator of success. -/
theorem localexit_windowHit {gamma : ℝ} {hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
    {j : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}} {L : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hg j nu L) {D a₁ : ℝ} (hD : 0 < D) (ha₁ : 0 < a₁)
    {y x : Vec d} (hx : x ∈ openCube y 1) {F : Set (Vec d)} (hF : IsClosed F)
    (f : openCube y 1 →ᵇ ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1)
    (hfF : ∀ z : openCube y 1, (z : Vec d) ∉ F → f z = 0)
    (hmean : ∀ z ∈ openCube y 1,
      (∫ w, (ContinuousPath.exitTime (openCube y 1) w).toReal ∂(L z).toMeasure) ≤ 1 / (2 * D))
    (hocc : a₁ / D ≤ ∫ w, cubeOccupation (openCube y 1) 0 f w ∂(L x).toMeasure) :
    ENNReal.ofReal (a₁ / (2 * (1 / a₁))) ≤ (L x).toMeasure
      (goodCubeWindowEvent (Real.toNNReal ((a₁ / 4) / D))
        (Real.toNNReal ((1 / a₁) / D)) (openCube y 1) F) := by
  let a := Real.toNNReal ((a₁ / 4) / D)
  let b := Real.toNNReal ((1 / a₁) / D)
  let Q := openCube y 1
  let μ := (L x).toMeasure
  let A := goodCubeWindowEvent a b Q F
  have hQ := (viscousCube_domain y 1).isOpen
  have hmA := measurableSet_goodCubeWindowEvent a b hQ hF
  have ha : (a : ℝ) = (a₁ / 4) / D := Real.coe_toNNReal _ (by positivity)
  have hb : (b : ℝ) = (1 / a₁) / D := Real.coe_toNNReal _ (by positivity)
  have hbpos : 0 < (b : ℝ) := hb.symm ▸ (by positivity)
  have hfin : ∀ z ∈ Q, (∫⁻ w, ContinuousPath.exitTime Q w ∂(L z).toMeasure) < ⊤ :=
    fun _ hz => viscous_mean_exit_finite hL y zero_lt_one hz
  have ha₁small : a₁ ≤ 1 / 2 := by
    have hu := hocc.trans ((localexit_occupation_le_exit hf0 hf1 (hfin x hx)).trans (hmean x hx))
    apply (div_le_div_iff_of_pos_right hD).mp
    convert hu using 1
    ring
  have hab : a ≤ b := by
    apply NNReal.coe_le_coe.mp
    rw [ha, hb, div_le_div_iff_of_pos_right hD, le_div_iff₀ ha₁]
    nlinarith only [ha₁small, ha₁, sq_nonneg a₁]
  obtain ⟨_, hM⟩ := hL.1
  have htail := localexit_expected_after_le hf0 hf1 hM b (1 / (2 * D)) hfin hx hmean
  have hsurv := localexit_survival_measureReal_le b hbpos (hfin x hx)
  have hlate : (∫ w, cubeOccupation Q 0 f w ∂μ) - (∫ w, cubeStoppedIntegral Q b f w ∂μ) ≤
      a₁ / (4 * D) := by
    refine htail.trans ((mul_le_mul_of_nonneg_right
      (hsurv.trans (div_le_div_of_nonneg_right (hmean x hx) hbpos.le)) (by positivity)).trans_eq ?_)
    rw [hb]
    field_simp
    ring
  have hia := integrable_viscous_cubeStoppedIntegral y 1 a f μ
  have hib := integrable_viscous_cubeStoppedIntegral y 1 b f μ
  have hearly : (∫ w, cubeStoppedIntegral Q a f w ∂μ) ≤ a₁ / (4 * D) := by
    rw [show a₁ / (4 * D) = (a : ℝ) by rw [ha]; ring]
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hia (integrable_const (a : ℝ)) (localexit_stopped_le hf0 hf1 a)
  have hwindow : (∫ w, cubeStoppedIntegral Q b f w ∂μ) - (∫ w, cubeStoppedIntegral Q a f w ∂μ) ≤
      μ.real A * (b : ℝ) := by
    rw [← integral_sub hib hia, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hmA]
    exact integral_mono (hib.sub hia) ((integrable_const _).indicator hmA)
      (localexit_stopped_diff_le hf0 hf1 hfF hab)
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ A)).mpr
  change a₁ / (2 * (1 / a₁)) ≤ μ.real A
  have hlower : a₁ / (2 * D) ≤ μ.real A * (b : ℝ) := by
    linarith only [hocc, hlate, hearly, hwindow,
      show a₁ / D = 4 * (a₁ / (4 * D)) by ring,
      show a₁ / (2 * D) = 2 * (a₁ / (4 * D)) by ring]
  calc
    _ = (a₁ / (2 * D)) / (b : ℝ) := by rw [hb]; field_simp
    _ ≤ _ := (div_le_iff₀ hbpos).mpr hlower


end SpontaneousStochasticity.Localexit
