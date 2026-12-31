module

public import SpontaneousStochasticity.Reversal.WeakMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import SpontaneousStochasticity.Reversal.Mean
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Convergence of unbounded quenched expectations

Continuous clipping reduces the tests to bounded continuous scalar tests.
A uniform annealed second moment of the observable controls the clipping
error in the first moment over the environments.
-/

public section

namespace SpontaneousStochasticity.Reversal

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction

variable {d : ℕ} {S E : Type*} [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration of a strongly measurable observable is measurable in the path law. -/
theorem measurable_reversal_expectation [CompleteSpace E] {Q : S → PathLaw d}
    (hQ : @Measurable _ _ inferInstance (borel (PathLaw d)) Q)
    {g : ContinuousPath (Vec d) → E} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun j => ∫ w, g w ∂(Q j).toMeasure) := by
  let K : Kernel S (ContinuousPath (Vec d)) :=
    ⟨fun j => (Q j).toMeasure, measurable_reversal_toMeasure hQ⟩
  let : IsMarkovKernel K := ⟨fun j => (Q j).2⟩
  exact hg.integral_kernel (κ := K)

private noncomputable def clipExpectation (r : ℝ) (x : E) : E :=
  (max 1 (‖x‖ / r))⁻¹ • x

private theorem continuous_clipExpectation (r : ℝ) : Continuous (clipExpectation (E := E) r) :=
  (((continuous_const.max (continuous_norm.div_const r))).inv₀
    (fun x => (zero_lt_one.trans_le (le_max_left 1 (‖x‖ / r))).ne')).smul continuous_id

private theorem norm_clipExpectation_le {r : ℝ} (hr : 0 < r) (x : E) :
    ‖clipExpectation r x‖ ≤ r := by
  unfold clipExpectation
  have hm : 0 < max (1 : ℝ) (‖x‖ / r) := zero_lt_one.trans_le (le_max_left _ _)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), ← div_eq_inv_mul, div_le_iff₀ hm]
  exact ((div_le_iff₀ hr).1 (le_max_right _ _)).trans_eq (mul_comm _ _)

private theorem norm_sub_clipExpectation_le {r : ℝ} (hr : 0 < r) (x : E) :
    ‖x - clipExpectation r x‖ ≤ r⁻¹ * ‖x‖ ^ (2 : ℕ) := by
  by_cases hx : ‖x‖ ≤ r
  · have h : ‖x‖ / r ≤ 1 := (div_le_iff₀ hr).2 (by simpa only [one_mul] using hx)
    simp only [clipExpectation, max_eq_left h, inv_one, one_smul, sub_self, norm_zero]
    positivity
  · unfold clipExpectation
    let a := (max (1 : ℝ) (‖x‖ / r))⁻¹
    change ‖x - a • x‖ ≤ _
    have ha : 0 ≤ a := inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _))
    have ha' : a ≤ 1 :=
      inv_le_one_of_one_le₀ (le_max_left _ _)
    calc
      ‖x - a • x‖ = ‖((1 : ℝ) - a) • x‖ := by rw [sub_smul, one_smul]
      _ = (1 - a) * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha')]
      _ ≤ ‖x‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 ha) (norm_nonneg x)
      _ ≤ r⁻¹ * ‖x‖ ^ (2 : ℕ) := by
        rw [show r⁻¹ * ‖x‖ ^ (2 : ℕ) = (‖x‖ / r) * ‖x‖ by rw [div_eq_mul_inv]; ring]
        exact le_mul_of_one_le_left (norm_nonneg _) ((le_div_iff₀ hr).2 (by simpa using le_of_not_ge hx))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem reversal_tendsto_integral_bounded {Q : ℕ → PathLaw d} {Q₀ : PathLaw d}
    (hQ : Tendsto Q atTop (𝓝 Q₀))
    {g : ContinuousPath (Vec d) → E} (hg : Continuous g) {r : ℝ} (hb : ∀ w, ‖g w‖ ≤ r) :
    Tendsto (fun n => ∫ w, g w ∂(Q n).toMeasure) atTop (𝓝 (∫ w, g w ∂Q₀.toMeasure)) := by
  let e := (Module.finBasis ℝ E).equivFunL
  let π i : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  have hgI (L : PathLaw d) : Integrable g L.toMeasure :=
    (integrable_const r).mono' hg.measurable.aestronglyMeasurable (ae_of_all _ hb)
  have he : Tendsto (fun n => e (∫ w, g w ∂(Q n).toMeasure)) atTop (𝓝 (e (∫ w, g w ∂Q₀.toMeasure))) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    let f : ContinuousPath (Vec d) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w => π i (g w)) ((π i).continuous.comp hg) (‖π i‖ * r)
      (fun w => ((π i).le_opNorm (g w)).trans (mul_le_mul_of_nonneg_left (hb w) (norm_nonneg _)))
    change Tendsto (fun n => π i (∫ w, g w ∂(Q n).toMeasure)) atTop
      (𝓝 (π i (∫ w, g w ∂Q₀.toMeasure)))
    simp_rw [← (π i).integral_comp_comm (hgI _)]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ f
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    (e.symm.continuous.tendsto _).comp he

private theorem reversal_integrable_of_square_finite (Q : PathLaw d)
    {g : ContinuousPath (Vec d) → E} (hg : Continuous g)
    (h : (∫⁻ w, ENNReal.ofReal (‖g w‖ ^ (2 : ℕ)) ∂Q.toMeasure) < ⊤) :
    Integrable g Q.toMeasure := by
  have hsq : Integrable (fun w => ‖g w‖ ^ (2 : ℕ)) Q.toMeasure :=
    ⟨(hg.norm.pow _).measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2 h⟩
  apply ((integrable_const (1 : ℝ)).add hsq).mono' hg.measurable.aestronglyMeasurable
  exact ae_of_all _ fun w => by
    change ‖g w‖ ≤ 1 + ‖g w‖ ^ (2 : ℕ)
    nlinarith only [sq_nonneg (‖g w‖ - 1)]

private theorem reversal_clipping_error {g : ContinuousPath (Vec d) → E} (hg : Continuous g)
    {Q : PathLaw d} {r : ℝ} (hr : 0 < r)
    (hfin : (∫⁻ w, ENNReal.ofReal (‖g w‖ ^ (2 : ℕ)) ∂Q.toMeasure) < ⊤) :
    ‖(∫ w, g w ∂Q.toMeasure) - (∫ w, clipExpectation r (g w) ∂Q.toMeasure)‖ₑ ≤
      ENNReal.ofReal r⁻¹ * ∫⁻ w, ENNReal.ofReal (‖g w‖ ^ (2 : ℕ)) ∂Q.toMeasure := by
  have hclip : Integrable (fun w => clipExpectation r (g w)) Q.toMeasure :=
    (integrable_const r).mono' ((continuous_clipExpectation r).comp hg).measurable.aestronglyMeasurable
      (ae_of_all _ fun w => norm_clipExpectation_le hr (g w))
  rw [← integral_sub (reversal_integrable_of_square_finite Q hg hfin) hclip,
    ← lintegral_const_mul _ (show Measurable (fun w => ENNReal.ofReal (‖g w‖ ^ (2 : ℕ))) from
      (hg.norm.pow _).measurable.ennreal_ofReal)]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_clipExpectation_le hr (g w))

private theorem reversal_ae_integrable_and_error {Q : S → PathLaw d}
    (μ : Measure S) (hQ : @Measurable _ _ inferInstance (borel (PathLaw d)) Q)
    {g : ContinuousPath (Vec d) → E} (hg : Continuous g)
    {C : ℝ≥0∞}
    (hC : C < ⊤)
    (h : (∫⁻ j, ∫⁻ w, ENNReal.ofReal (‖g w‖ ^ (2 : ℕ)) ∂(Q j).toMeasure ∂μ) ≤ C) :
    (∀ᵐ j ∂μ, Integrable g (Q j).toMeasure) ∧
    ∀ r > 0, (∫⁻ j, ‖(∫ w, g w ∂(Q j).toMeasure) -
      (∫ w, clipExpectation r (g w) ∂(Q j).toMeasure)‖ₑ ∂μ) ≤ ENNReal.ofReal r⁻¹ * C := by
  have hm : Measurable (fun j => ∫⁻ w, ENNReal.ofReal (‖g w‖ ^ (2 : ℕ)) ∂(Q j).toMeasure) :=
    (Measure.measurable_lintegral (hg.norm.pow _).measurable.ennreal_ofReal).comp
      (measurable_reversal_toMeasure hQ)
  have hfin := ae_lt_top hm (h.trans_lt hC).ne
  refine ⟨hfin.mono (fun j hj => reversal_integrable_of_square_finite (Q j) hg hj), ?_⟩
  intro r hr
  refine (lintegral_mono_ae (hfin.mono (fun j hj => reversal_clipping_error hg hr hj))).trans ?_
  rw [lintegral_const_mul _ hm]
  exact mul_le_mul_right h _

/-- The quenched expectations converge in measure when their continuous test
has uniformly bounded annealed second moments. -/
theorem tendstoInMeasure_reversal_expectation (μ : Measure S) [IsFiniteMeasure μ]
    {F : ℕ → S → PathLaw d} {L : S → PathLaw d}
    (hF : ∀ n, @Measurable _ _ inferInstance (borel (PathLaw d)) (F n))
    (hL : @Measurable _ _ inferInstance (borel (PathLaw d)) L)
    (hlim : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 (L j)))
    {g : ContinuousPath (Vec d) → E} (hg : Continuous g)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hmom : ∀ n, (∫⁻ j, ∫⁻ w, ENNReal.ofReal (‖g w‖ ^ (2 : ℕ)) ∂(F n j).toMeasure ∂μ) ≤ C) :
    (∀ᵐ j ∂μ, Integrable g (L j).toMeasure) ∧ TendstoInMeasure μ
      (fun n j => ∫ w, g w ∂(F n j).toMeasure) atTop (fun j => ∫ w, g w ∂(L j).toMeasure) := by
  let m n j := ∫ w, g w ∂(F n j).toMeasure
  let b j := ∫ w, g w ∂(L j).toMeasure
  have hlimMom : (∫⁻ j, ∫⁻ w, ENNReal.ofReal (‖g w‖ ^ (2 : ℕ)) ∂(L j).toMeasure ∂μ) ≤ C :=
    (reversal_lintegral_le_liminf μ hF hlim (hg.norm.pow 2) (fun _ => sq_nonneg _)).trans
      ((liminf_le_liminf (Eventually.of_forall hmom)).trans (liminf_const C).le)
  obtain ⟨hi, herror⟩ := reversal_ae_integrable_and_error μ hL hg hC hlimMom
  refine ⟨hi, tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_⟩
  have hm n := measurable_reversal_expectation (hF n) hg.measurable.stronglyMeasurable
  have hb := measurable_reversal_expectation hL hg.measurable.stronglyMeasurable
  simp_rw [eLpNorm_one_eq_lintegral_enorm ((hm _).sub hb).aestronglyMeasurable, Pi.sub_apply]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε₂ := ENNReal.half_pos hε.ne'
  have hsmall : Tendsto (fun k : ℕ => ENNReal.ofReal (((k : ℝ) + 1)⁻¹) * (C + C))
      atTop (𝓝 0) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_mul, one_div] using
      ENNReal.Tendsto.mul_const hh (Or.inr (ENNReal.add_lt_top.2 ⟨hC, hC⟩).ne)
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 hsmall _ hε₂).exists
  let r := (k : ℝ) + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  let g' w := clipExpectation r (g w)
  have hg' := (continuous_clipExpectation r).comp hg
  have hnorm (w : ContinuousPath (Vec d)) : ‖g' w‖ ≤ r := norm_clipExpectation_le hr (g w)
  have hv (Q : PathLaw d) : ‖∫ w, g' w ∂Q.toMeasure‖ ≤ r := by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := Q.toMeasure) (ae_of_all _ hnorm))
  let m' n j := ∫ w, g' w ∂(F n j).toMeasure
  let b' j := ∫ w, g' w ∂(L j).toMeasure
  have hm' n := measurable_reversal_expectation (hF n) hg'.measurable.stronglyMeasurable
  have hb' := measurable_reversal_expectation hL hg'.measurable.stronglyMeasurable
  have hmiddle : Tendsto (fun n => ∫⁻ j, ‖m' n j - b' j‖ₑ ∂μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => ∫ j, ‖m' n j - b' j‖ ∂μ) atTop (𝓝 0) := by
      have ht₀ := tendsto_integral_of_dominated_convergence
        (μ := μ) (f := fun _ : S => (0 : ℝ)) (F := fun n j => ‖m' n j - b' j‖) (fun _ => r + r)
      rw [integral_zero] at ht₀
      refine ht₀ (fun n => ((hm' n).sub hb').norm.aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun j => ?_) (ae_of_all _ fun j => ?_)
      · rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans
          (add_le_add (hv (F n j)) (hv (L j)))
      · have htj := ((reversal_tendsto_integral_bounded (hlim j) hg' hnorm).sub
          (tendsto_const_nhds (x := b' j))).norm
        change Tendsto (fun n => ‖m' n j - b' j‖) atTop (𝓝 ‖b' j - b' j‖) at htj
        simpa only [sub_self, norm_zero] using htj
    have hI n : Integrable (fun j => m' n j - b' j) μ :=
      (integrable_const (r + r)).mono' ((hm' n).sub hb').aestronglyMeasurable
        (ae_of_all _ fun j => (norm_sub_le _ _).trans (add_le_add (hv (F n j)) (hv (L j))))
    simpa only [Function.comp_def, ENNReal.ofReal_zero, ofReal_integral_norm_eq_lintegral_enorm (hI _)] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hmiddle _ hε₂] with n hn
  have h₁ := (reversal_ae_integrable_and_error μ (hF n) hg hC (hmom n)).2 r hr
  have h₂ := herror r hr
  have htriangle (j : S) :
      ‖m n j - b j‖ₑ ≤ ‖m' n j - b' j‖ₑ + (‖m n j - m' n j‖ₑ + ‖b j - b' j‖ₑ) := by
    simp only [← edist_eq_enorm_sub]
    calc
      _ ≤ edist (m n j) (m' n j) + edist (m' n j) (b j) := edist_triangle _ _ _
      _ ≤ edist (m n j) (m' n j) + (edist (m' n j) (b' j) + edist (b' j) (b j)) :=
        add_le_add le_rfl (edist_triangle _ _ _)
      _ = _ := by rw [edist_comm (b' j) (b j), add_left_comm]
  calc
    _ ≤ ∫⁻ j, ‖m' n j - b' j‖ₑ + (‖m n j - m' n j‖ₑ + ‖b j - b' j‖ₑ) ∂μ :=
      lintegral_mono htriangle
    _ = (∫⁻ j, ‖m' n j - b' j‖ₑ ∂μ) +
        ((∫⁻ j, ‖m n j - m' n j‖ₑ ∂μ) + (∫⁻ j, ‖b j - b' j‖ₑ ∂μ)) := by
      have hmiddleMeas : Measurable (fun j => ‖m' n j - b' j‖ₑ) := ((hm' n).sub hb').enorm
      have hfirstMeas : Measurable (fun j => ‖m n j - m' n j‖ₑ) := ((hm n).sub (hm' n)).enorm
      rw [lintegral_add_left hmiddleMeas, lintegral_add_left hfirstMeas]
    _ ≤ ε / 2 + ENNReal.ofReal r⁻¹ * (C + C) := by
      rw [mul_add]
      exact add_le_add hn (add_le_add h₁ h₂)
    _ ≤ ε := (add_le_add le_rfl hk).trans_eq (ENNReal.add_halves _)

/-- Fatou along a subsequence transfers a power bound for continuous functions
of converging quenched expectations and scales. -/
theorem reversal_lintegral_rpow_le_of_tendstoInMeasure {μ : Measure S}
    {f : ℕ → S → E} {g : S → E}
    (hfg : TendstoInMeasure μ f atTop g) (hf : ∀ n, Measurable (f n))
    {R : ℕ → ℝ} {R₀ : ℝ} (hR : Tendsto R atTop (𝓝 R₀))
    {Φ : ℝ × E → ℝ≥0∞} (hΦ : Continuous Φ) {B : ℝ → ℝ≥0∞} (hB : Continuous B)
    {p : ℝ} (hp : 0 < p)
    (h : ∀ n, (∫⁻ j, Φ (R n, f n j) ∂μ) ^ p⁻¹ ≤ B (R n)) :
    (∫⁻ j, Φ (R₀, g j) ∂μ) ^ p⁻¹ ≤ B R₀ := by
  obtain ⟨k, hk, hpoint⟩ := hfg.exists_seq_tendsto_ae
  have hrs := hR.comp hk.tendsto_atTop
  have ht := ((ENNReal.continuous_rpow_const (y := p)).comp hB).continuousAt.tendsto.comp hrs
  apply (ENNReal.rpow_inv_le_iff hp).2
  calc
    _ ≤ ∫⁻ j, liminf (fun n => Φ (R (k n), f (k n) j)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hpoint] with j hj
      exact ((hΦ.tendsto _).comp (hrs.prodMk_nhds hj)).liminf_eq.ge
    _ ≤ liminf (fun n => ∫⁻ j, Φ (R (k n), f (k n) j) ∂μ) atTop :=
      lintegral_liminf_le (fun n => hΦ.measurable.comp (measurable_const.prodMk (hf (k n))))
    _ ≤ B R₀ ^ p :=
      (liminf_le_liminf (Eventually.of_forall fun n => (ENNReal.rpow_inv_le_iff hp).1 (h (k n)))).trans
        ht.liminf_eq.le

end SpontaneousStochasticity.Reversal
