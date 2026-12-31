module

public import SpontaneousStochasticity.Riesz.BoxOrbit
import SpontaneousStochasticity.Riesz.CenteredBoxFrequency
import Mathlib.MeasureTheory.Integral.Prod

/-! # The anisotropic window error for centered stationary inputs -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral Filter
open scoped ENNReal FourierTransform Topology Matrix

variable {d : ℕ}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def weightMeasure (d : ℕ) : Measure (E d) :=
  volume.withDensity (fun w => ENNReal.ofReal (rieszUnitCubeWeight d w))

private noncomputable def scaledWeightMeasure (d : ℕ) : Measure (E d) :=
  (weightMeasure d).map (fun w => (2 * Real.pi) • w)

private theorem measurable_boxFrequency (R : ℝ) (n : E d) :
    Measurable (anisotropicBoxFrequency R n) := by
  apply Continuous.measurable
  unfold anisotropicBoxFrequency
  fun_prop

private theorem gradientSymbolAction_single_apply (ξ : E d) (i j : Fin d) :
    gradientSymbolAction ξ (EuclideanSpace.single j 1) i = euclideanGradientSymbol ξ i j := by
  simp [gradientSymbolAction, Matrix.mulVec_single]

private theorem measurable_gradientSymbolAction' (v : E d) :
    Measurable (fun ξ => gradientSymbolAction ξ v) := by
  simp only [gradientSymbolAction_eq]
  exact (((continuous_id.inner continuous_const).measurable).div
    (continuous_norm.measurable.pow_const 2)).smul measurable_id

private theorem anisotropicBoxFrequency_smul (R t : ℝ) (n w : E d) :
    anisotropicBoxFrequency R n (t • w) = t • anisotropicBoxFrequency R n w := by
  simp only [anisotropicBoxFrequency, real_inner_smul_left, ← smul_smul, ← smul_sub, smul_add]
  rw [smul_comm R⁻¹ t, smul_comm (R ^ 2)⁻¹ t]

private theorem symbol_scale_frequency (R : ℝ) (n ξ w : E d) :
    euclideanGradientSymbol ((2 * Real.pi)⁻¹ • ξ + anisotropicBoxFrequency R n w) =
      euclideanGradientSymbol (ξ + anisotropicBoxFrequency R n ((2 * Real.pi) • w)) := by
  have hc : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h := euclideanGradientSymbol_smul (2 * Real.pi) hc
    ((2 * Real.pi)⁻¹ • ξ + anisotropicBoxFrequency R n w)
  rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul,
    ← anisotropicBoxFrequency_smul] at h
  exact h.symm

private theorem box_entry_integral_inner_le (R : ℝ) (n ξ : E d) (i j : Fin d) :
    (∫ w, ‖(euclideanGradientSymbol
        ((2 * Real.pi)⁻¹ • ξ + anisotropicBoxFrequency R n w) i j : ℂ) -
        (euclideanGradientSymbol ξ i j : ℂ)‖ ^ 2 * rieszUnitCubeWeight d w) ≤
      ∫ w, ‖gradientSymbolAction (ξ + anisotropicBoxFrequency R n w)
          (EuclideanSpace.single j 1) - gradientSymbolAction ξ (EuclideanSpace.single j 1)‖ ^ 2
        ∂scaledWeightMeasure d := by
  let v : E d := EuclideanSpace.single j 1
  let V (w : E d) :=
    ‖gradientSymbolAction (ξ + anisotropicBoxFrequency R n w) v - gradientSymbolAction ξ v‖ ^ 2
  have hV : Measurable V :=
    (((measurable_gradientSymbolAction' v).comp (measurable_const.add (measurable_boxFrequency R n))).sub
      measurable_const).norm.pow_const 2
  have hn (w : E d) : V w ≤ (2 * ‖v‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _
    exact (add_le_add (norm_gradientSymbolAction_le _ _) (norm_gradientSymbolAction_le _ _))
      |>.trans_eq (two_mul _).symm
  have hv (w : E d) : 0 ≤ V w := sq_nonneg _
  let M := (2 * ‖v‖) ^ 2
  have hc : Measurable (fun w : E d => (2 * Real.pi) • w) :=
    (continuous_const_smul _).measurable
  have hweight (w : E d) : 0 ≤ rieszUnitCubeWeight d w := sq_nonneg _
  change _ ≤ ∫ w, V w ∂scaledWeightMeasure d
  have hmap : (∫ w, V w ∂scaledWeightMeasure d) =
      ∫ w, V ((2 * Real.pi) • w) ∂weightMeasure d :=
    integral_map hc.aemeasurable hV.aestronglyMeasurable
  rw [hmap]
  change _ ≤ ∫ w, V ((2 * Real.pi) • w) ∂volume.withDensity
    (fun w => ENNReal.ofReal (rieszUnitCubeWeight d w))
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_rieszUnitCubeWeight d).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi : Integrable (fun w => (ENNReal.ofReal (rieszUnitCubeWeight d w)).toReal •
      V ((2 * Real.pi) • w)) := by
    apply ((integrable_rieszUnitCubeWeight d).mul_const M).mono
      ((measurable_rieszUnitCubeWeight d).ennreal_ofReal.ennreal_toReal.smul
        (hV.comp hc)).aestronglyMeasurable
    refine ae_of_all _ fun w => ?_
    change ‖(ENNReal.ofReal (rieszUnitCubeWeight d w)).toReal • V ((2 * Real.pi) • w)‖ ≤ _
    rw [ENNReal.toReal_ofReal (hweight w), smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (hv _),
      Real.norm_of_nonneg (mul_nonneg (hweight w) (show 0 ≤ M from sq_nonneg _))]
    rw [Real.norm_of_nonneg (hweight w)]
    exact mul_le_mul_of_nonneg_left (hn _) (hweight w)
  apply integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (sq_nonneg _) (hweight w)) hi
  refine ae_of_all _ fun w => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (hweight w), smul_eq_mul, mul_comm (rieszUnitCubeWeight d w),
    symbol_scale_frequency, ← Complex.ofReal_sub, Complex.norm_real]
  apply mul_le_mul_of_nonneg_right _ (hweight w)
  apply pow_le_pow_left₀ (norm_nonneg _)
  let Y := gradientSymbolAction (ξ + anisotropicBoxFrequency R n ((2 * Real.pi) • w)) v -
    gradientSymbolAction ξ v
  have hcoord : Y i = euclideanGradientSymbol
      (ξ + anisotropicBoxFrequency R n ((2 * Real.pi) • w)) i j - euclideanGradientSymbol ξ i j := by
    simp only [Y, v, PiLp.sub_apply, gradientSymbolAction_single_apply]
  rw [← hcoord]
  exact PiLp.norm_apply_le Y i

private theorem box_entry_integral_le (R : ℝ) (n : E d) (i j : Fin d)
    (μ : Measure (E d)) [IsFiniteMeasure μ] :
    (∫ ξ, (∫ w, ‖(euclideanGradientSymbol
        ((2 * Real.pi)⁻¹ • ξ + anisotropicBoxFrequency R n w) i j : ℂ) -
        (euclideanGradientSymbol ξ i j : ℂ)‖ ^ 2 * rieszUnitCubeWeight d w) ∂μ) ≤
      ∫ z, ‖gradientSymbolAction (z.1 + anisotropicBoxFrequency R n z.2)
          (EuclideanSpace.single j 1) - gradientSymbolAction z.1 (EuclideanSpace.single j 1)‖ ^ 2
        ∂(μ.prod (scaledWeightMeasure d)) := by
  let v : E d := EuclideanSpace.single j 1
  let V (ξ w : E d) :=
    ‖gradientSymbolAction (ξ + anisotropicBoxFrequency R n w) v - gradientSymbolAction ξ v‖ ^ 2
  have hm : Measurable (Function.uncurry V) :=
    ((((measurable_gradientSymbolAction' v).comp
      (measurable_fst.add ((measurable_boxFrequency R n).comp measurable_snd))).sub
      ((measurable_gradientSymbolAction' v).comp measurable_fst)).norm.pow_const 2)
  have hn (ξ w : E d) : V ξ w ≤ (2 * ‖v‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _
    exact (add_le_add (norm_gradientSymbolAction_le _ _) (norm_gradientSymbolAction_le _ _))
      |>.trans_eq (two_mul _).symm
  have hv (ξ w : E d) : 0 ≤ V ξ w := sq_nonneg _
  let M := (2 * ‖v‖) ^ 2
  let : IsFiniteMeasure (weightMeasure d) :=
    isFiniteMeasure_withDensity_ofReal (integrable_rieszUnitCubeWeight d).2
  let : IsFiniteMeasure (scaledWeightMeasure d) := Measure.isFiniteMeasure_map _ _
  have hprod : Integrable (Function.uncurry V) (μ.prod (scaledWeightMeasure d)) :=
    (integrable_const M).mono hm.aestronglyMeasurable (ae_of_all _ fun z => by
      exact (Real.norm_of_nonneg (hv z.1 z.2)).trans_le
        ((hn z.1 z.2).trans_eq (Real.norm_of_nonneg (sq_nonneg _)).symm))
  rw [← integral_integral hprod]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun ξ => integral_nonneg (fun w => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact hprod.integral_prod_left
  · exact ae_of_all _ fun ξ => box_entry_integral_inner_le R n ξ i j

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every scalar entry of the normalized window error tends to zero for a
vector whose stationary spectral measure has no atom at zero. -/
theorem tendsto_rieszBoxEntryError_centered
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
    (hcont : ∀ f, Continuous fun x => U x f)
    (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) (i j : Fin d) (f : H)
    (hf : (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure (EuclideanSpace ℝ (Fin d)))
      {0} = 0) {ι : Type*} {l : Filter ι} (R : ι → ℝ)
    (hR : ∀ a, R a ≠ 0) (hlim : Tendsto R l atTop) :
    Tendsto (fun a =>
      ‖rieszBoxEntryError U hzero hadd hcont (R a) (hR a) n hn i j f‖ ^ 2 /
        (volume (rieszAnisotropicBox (R a) (hR a) n hn)).toReal) l (𝓝 0) := by
  let μ : Measure (E d) := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let : IsFiniteMeasure (weightMeasure d) :=
    isFiniteMeasure_withDensity_ofReal (integrable_rieszUnitCubeWeight d).2
  let : IsFiniteMeasure (scaledWeightMeasure d) := Measure.isFiniteMeasure_map _ _
  refine squeeze_zero' (.of_forall fun _ => div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
    ?_ ((tendsto_integral_anisotropicBox_centered n (EuclideanSpace.single j 1) μ
      (scaledWeightMeasure d) hf).comp hlim)
  refine .of_forall fun a => ?_
  rw [rieszBoxEntryError, rieszSpatialGradientEntry, rieszBoxOrbit, rieszBoxOrbit,
    norm_sq_rieszAnisotropicBoxError_div U hzero hadd hcont]
  exact box_entry_integral_le (R a) n i j μ

end SpontaneousStochasticity.Riesz
