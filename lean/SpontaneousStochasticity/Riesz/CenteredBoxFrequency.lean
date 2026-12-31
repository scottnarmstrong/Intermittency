module

public import SpontaneousStochasticity.Riesz.BoxFrequency
public import SpontaneousStochasticity.TranslationSpectral.ShellConsequences
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The centered contribution to the box error

The inverse frequency map tends to zero, and the Euclidean symbol is
continuous away from the zero frequency. The spectral measure of a
centered shell observable does not charge that exceptional point.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The inverse frequency map of each fixed frequency tends to zero. -/
theorem tendsto_anisotropicBoxFrequency (n w : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun R : ℝ => anisotropicBoxFrequency R n w) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h₂ : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.pow 2
  simpa only [anisotropicBoxFrequency, zero_smul, add_zero] using
    (h.smul_const (⟪w, n⟫ • n)).add (h₂.smul_const (w - ⟪w, n⟫ • n))

private theorem continuousAt_gradientSymbolAction (v : EuclideanSpace ℝ (Fin d))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    ContinuousAt (fun x => gradientSymbolAction x v) ξ := by
  simp only [gradientSymbolAction_eq]
  have hnum : Continuous (fun x : EuclideanSpace ℝ (Fin d) => ⟪x, v⟫) :=
    continuous_id.inner continuous_const
  have hden : Continuous (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) :=
    continuous_norm.pow 2
  exact (hnum.continuousAt.div hden.continuousAt (pow_ne_zero _ (norm_ne_zero_iff.mpr hξ))).smul
    continuousAt_id

private theorem measurable_gradientSymbolAction (v : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ξ => gradientSymbolAction ξ v := by
  simp only [gradientSymbolAction_eq]
  exact (((continuous_id.inner continuous_const).measurable).div
    (continuous_norm.measurable.pow_const 2)).smul measurable_id

/-- The nonzero-frequency error vanishes against a finite spectral measure
with no atom at zero and a finite measure of window frequencies. -/
theorem tendsto_integral_anisotropicBox_centered
    (n v : EuclideanSpace ℝ (Fin d)) (μ η : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure η] (hμ : μ {0} = 0) :
    Tendsto (fun R : ℝ => ∫ z,
      ‖gradientSymbolAction (z.1 + anisotropicBoxFrequency R n z.2) v -
        gradientSymbolAction z.1 v‖ ^ 2 ∂(μ.prod η)) atTop (𝓝 0) := by
  have hne : ∀ᵐ z ∂(μ.prod η), z.1 ≠ (0 : EuclideanSpace ℝ (Fin d)) := by
    rw [Measure.ae_prod_iff_ae_ae]
    · have hμ' : ∀ᵐ ξ ∂μ, ξ ≠ 0 := by
        rw [ae_iff]
        simpa only [not_not] using (show μ {ξ | ξ = 0} = 0 from hμ)
      exact hμ'.mono fun _ hξ => ae_of_all _ fun _ => hξ
    · exact (measurable_fst (measurableSet_singleton _)).compl
  have hz : (∫ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂(μ.prod η)) = 0 :=
    integral_zero _ _
  rw [← hz]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * ‖v‖) ^ 2)
  · apply Eventually.of_forall
    intro R
    have hc : Continuous (anisotropicBoxFrequency R n) := by unfold anisotropicBoxFrequency; fun_prop
    have hs := measurable_gradientSymbolAction v
    exact (((hs.comp (measurable_fst.add (hc.measurable.comp measurable_snd))).sub
      (hs.comp measurable_fst)).norm.pow_const 2).aestronglyMeasurable
  · exact Eventually.of_forall fun R => ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
      exact (norm_sub_le _ _).trans
        ((add_le_add (norm_gradientSymbolAction_le _ _) (norm_gradientSymbolAction_le _ _)).trans_eq
          (two_mul _).symm)
  · exact integrable_const _
  · filter_upwards [hne] with z hξ
    have ht := (tendsto_anisotropicBoxFrequency n z.2).const_add z.1
    rw [add_zero] at ht
    have hp := (continuousAt_gradientSymbolAction v hξ).tendsto.comp ht
    have hd := (hp.sub (tendsto_const_nhds (x := gradientSymbolAction z.1 v))).norm.pow 2
    simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hd

/-- A centered shell observable has no zero-frequency spectral mass. -/
theorem shellSpectralMeasure_zero_of_mean_zero (hP : ShellLaw d gamma cstar P)
    (f : Lp ℂ 2 P.toMeasure) (hf : (∫ j, f j ∂P.toMeasure) = 0) :
    (shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by
  have h := inner_unitarySpectralProjection (shellEuclideanTranslation hP)
    (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
    (continuous_shellEuclideanTranslation hP) {(0 : EuclideanSpace ℝ (Fin d))}
    (measurableSet_singleton _) f
  change inner ℂ f (shellSpectralProjection hP {0} (measurableSet_singleton _) f) =
    (((shellSpectralMeasure hP f : Measure (EuclideanSpace ℝ (Fin d))).real {0} : ℝ) : ℂ) at h
  have hz : Lp.const 2 P.toMeasure (0 : ℂ) = 0 := by
    apply Lp.ext
    exact (Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := (0 : ℂ))).trans
      (Lp.coeFn_zero _ _ _).symm
  rw [shellSpectralProjection_zero_eq_mean hP f, hf, hz, inner_zero_right,
    Eq.comm, Complex.ofReal_eq_zero, measureReal_def, ENNReal.toReal_eq_zero_iff] at h
  exact h.resolve_right (measure_ne_top _ _)

end SpontaneousStochasticity.Riesz
