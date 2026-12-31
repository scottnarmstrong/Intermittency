module

public import MatrixChaos.Common.FieldLaw.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import MatrixChaos.Energy.Sub.SpatialIntegral

/-! The Hölder estimate for a spatial energy weighted by an independent past. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

private theorem integral_abs_rpow_noiseWeighted_le {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure S} {a : Ω → S → ℝ} (ham : Measurable (Function.uncurry a))
    {b : S → ℝ≥0} (hbm : Measurable b) (hb : Integrable (fun x => (b x : ℝ)) μ)
    {q M : ℝ} (hq : 1 ≤ q)
    (hM : ∀ x, Integrable (fun ω => |a ω x| ^ q) P ∧ (∫ ω, |a ω x| ^ q ∂P) ≤ M) :
    Integrable (fun ω => |∫ x, (b x : ℝ) * a ω x ∂μ| ^ q) P ∧
      (∫ ω, |∫ x, (b x : ℝ) * a ω x ∂μ| ^ q ∂P) ≤ M * (∫ x, (b x : ℝ) ∂μ) ^ q := by
  let ν := μ.withDensity fun x => (b x : ℝ≥0∞)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hb0 : ∀ x, 0 ≤ (b x : ℝ) := fun x => (b x).coe_nonneg
  have hνmass : ν Set.univ = ENNReal.ofReal (∫ x, (b x : ℝ) ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hb (.of_forall hb0)]
    exact lintegral_congr fun _ => ENNReal.ofReal_coe_nnreal.symm
  let : IsFiniteMeasure ν := ⟨hνmass ▸ ENNReal.ofReal_lt_top⟩
  have hr : ν.real Set.univ = ∫ x, (b x : ℝ) ∂μ := by
    rw [Measure.real, hνmass, ENNReal.toReal_ofReal (integral_nonneg hb0)]
  have hR : Integrable (fun z : Ω × S => |a z.1 z.2| ^ q) (P.prod ν) := by
    have hm : Measurable fun z : Ω × S => |a z.1 z.2| ^ q :=
      (continuous_abs.measurable.comp ham).pow_const _
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨.of_forall fun x => (hM x).1, ?_⟩
    refine (integrable_const M).mono' (hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg (a ω x)) _)]
      using (hM x).2
  have hLp : MemLp (Function.uncurry a) (ENNReal.ofReal q) (P.prod ν) :=
    (integrable_norm_rpow_iff ham.aestronglyMeasurable (by positivity) ENNReal.ofReal_ne_top).1
      (by simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le, Function.uncurry] using hR)
  obtain ⟨hl, hle⟩ := Energy.memLp_spatialIntegral hq ham hLp
  have hli : Integrable (fun ω => |∫ x, a ω x ∂ν| ^ q) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using hl.integrable_norm_rpow'
  have he (ω : Ω) : (∫ x, a ω x ∂ν) = ∫ x, (b x : ℝ) * a ω x ∂μ :=
    integral_withDensity_eq_integral_smul hbm (a ω)
  simp_rw [he] at hli hle
  refine ⟨hli, hle.trans ?_⟩
  have hμ : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
  calc
    _ ≤ (ν.real Set.univ) ^ (q - 1) * (∫ _ : S, M ∂ν) := by
      exact mul_le_mul_of_nonneg_left
        (integral_mono hR.integral_prod_right (integrable_const M) (fun x => (hM x).2))
        (Real.rpow_nonneg hμ _)
    _ = _ := by
      rw [integral_const, smul_eq_mul]
      calc
        _ = M * (ν.real Set.univ ^ (q - 1) * ν.real Set.univ) := by ring
        _ = _ := by rw [← Real.rpow_add_one' hμ (by linarith), sub_add_cancel, hr]

/-- If the weight field is independent of the field with uniformly bounded point
moments, the weighted integral inherits the moment bound times the corresponding
moment of the mass of the weight field. -/
theorem integral_abs_rpow_noiseWeighted_indep_le {Ω S : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure S} [SFinite μ] {a : Ω → S → ℝ} (ham : Measurable (Function.uncurry a))
    {q M : ℝ} (hq : 1 ≤ q) (hM0 : 0 ≤ M)
    (hM : ∀ x, Integrable (fun ω => |a ω x| ^ q) P ∧ (∫ ω, |a ω x| ^ q ∂P) ≤ M)
    {b : Ω → S → ℝ≥0} (hb : ∀ᵐ ω ∂P, Integrable (fun x => (b ω x : ℝ)) μ)
    (hbmom : Integrable (fun ω => (∫ x, (b ω x : ℝ) ∂μ) ^ q) P)
    {𝓕 : MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap a inferInstance) 𝓕 P)
    (hbm : Measurable[𝓕.prod inferInstance] (Function.uncurry b)) :
    Integrable (fun ω => |∫ x, (b ω x : ℝ) * a ω x ∂μ| ^ q) P ∧
      (∫ ω, |∫ x, (b ω x : ℝ) * a ω x ∂μ| ^ q ∂P) ≤
        M * (∫ ω, (∫ x, (b ω x : ℝ) ∂μ) ^ q ∂P) := by
  let : MeasurableSpace Ω := mΩ
  let J (ω ω' : Ω) := ∫ x, (b ω x : ℝ) * a ω' x ∂μ
  let H (ω : Ω) := M * (∫ x, (b ω x : ℝ) ∂μ) ^ q
  let k (z : Ω × S × ℝ) := (b z.1 z.2.1 : ℝ) * z.2.2
  let f (z : Ω × ℝ) := ENNReal.ofReal (|z.2| ^ q)
  have hqa : 0 ≤ q := zero_le_one.trans hq
  have hk : Measurable[𝓕.prod (inferInstance : MeasurableSpace (S × ℝ))] k :=
    (measurable_coe_nnreal_real.comp
      (hbm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
      (measurable_snd.comp measurable_snd)
  have hf : Measurable[𝓕.prod (inferInstance : MeasurableSpace ℝ)] f :=
    (((continuous_abs.measurable.comp measurable_snd).pow_const _).ennreal_ofReal)
  have hbm' : Measurable (Function.uncurry b) :=
    hbm.mono (sup_le_sup (MeasurableSpace.comap_mono h𝓕) le_rfl) le_rfl
  have hJ : Measurable fun ω => J ω ω :=
    ((measurable_coe_nnreal_real.comp hbm').mul ham).stronglyMeasurable.integral_prod_right'.measurable
  have hJM : AEStronglyMeasurable (fun ω => |J ω ω| ^ q) P :=
    ((continuous_abs.measurable.comp hJ).pow_const _).aestronglyMeasurable
  have hpos : ∀ ω, 0 ≤ |J ω ω| ^ q := fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hH0 (ω) : 0 ≤ H ω :=
    mul_nonneg hM0 (Real.rpow_nonneg (integral_nonneg fun x => (b ω x).coe_nonneg) _)
  have hHi : Integrable H P := hbmom.const_mul M
  have hbd : (∫⁻ ω, ENNReal.ofReal (|J ω ω| ^ q) ∂P) ≤
      ENNReal.ofReal (∫ ω, H ω ∂P) := by
    rw [lintegral_integral_field_indep_eq h𝓕 ham hind μ hk hf,
      ofReal_integral_eq_lintegral_ofReal hHi (.of_forall hH0)]
    refine lintegral_mono_ae (hb.mono fun ω hω => ?_)
    have hm : Measurable (b ω) := hbm'.comp measurable_prodMk_left
    obtain ⟨hint, hle⟩ := integral_abs_rpow_noiseWeighted_le ham hm hω hq hM
    change (∫⁻ ω', ENNReal.ofReal (|J ω ω'| ^ q) ∂P) ≤ ENNReal.ofReal (H ω)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hle
  have hi := (lintegral_ofReal_ne_top_iff_integrable hJM (.of_forall hpos)).1
    (hbd.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hpos),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hH0)] at hbd
  exact ⟨hi, hbd.trans_eq (integral_const_mul M _)⟩

end MatrixChaos.Noise
