module

public import SpontaneousStochasticity.Radial.Mollifier
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The radial convolution as an average against a probability kernel -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Radial MeasureTheory
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal Convolution

/-- The probability kernel in the stationary inverse reads the source
convolution at the origin, with the reflected kernel required by the
convolution convention in sections/05-contraction.tex:323–325. -/
theorem reinsertion_radial_probability_kernel {d : ℕ} (ζ : Vec d → ℝ) (m : ℤ)
    (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) (hnn : ∀ x, 0 ≤ ζ x)
    (hrad : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hzero : ∀ x, (1 / 2 : ℝ) ≤ euclideanNorm x → ζ x = 0)
    (hmass : ∫ x, ζ x = 1) :
    let η := volume.withDensity (fun y => ENNReal.ofReal (radialMollifier ζ m (-y)))
    IsProbabilityMeasure η ∧
      ∀ F : Vec d → HilbertVec d,
        (∫ y, F y ∂η) = (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) 0 := by
  intro η
  let r : ℝ := (3 : ℝ) ^ m
  let κ := radialMollifier ζ m
  have hr : 0 < r := by dsimp [r]; positivity
  have hκ : Continuous κ := continuous_const.mul (hζ.comp (continuous_id.const_smul r⁻¹))
  have hκcs : HasCompactSupport κ := (hζc.comp_smul (inv_ne_zero hr.ne')).mul_left
  have hκnn (x : Vec d) : 0 ≤ κ x := mul_nonneg (by positivity) (hnn _)
  have heven (x : Vec d) : κ (-x) = κ x := by
    change (r ^ d)⁻¹ * ζ (r⁻¹ • (-x)) = (r ^ d)⁻¹ * ζ (r⁻¹ • x)
    rw [hrad (a := r⁻¹ • (-x)) (b := r⁻¹ • x) (by rw [smul_neg, euclideanNorm_neg])]
  have hmassE := (radial_mollifier_spec ζ m hζ hζc hnn hrad hzero hmass).2.2.2.2.2
  have hmassV : (∫ x, κ x) = 1 := by
    have he := (measurePreserving_toEuc d).integral_comp (measurableEmbedding_toEuc d)
      (κ ∘ (toEuc.symm : EuclideanSpace ℝ (Fin d) → Vec d))
    have he' : (∫ x, κ x) = ∫ y, κ (toEuc.symm y) := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using he
    exact he'.trans hmassE
  refine ⟨⟨?_⟩, ?_⟩
  · rw [show η = volume.withDensity (fun y => ENNReal.ofReal (κ (-y))) from rfl, withDensity_apply _ MeasurableSet.univ]
    simp_rw [heven]
    rw [Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hκ.integrable_of_hasCompactSupport hκcs)
        (Filter.Eventually.of_forall hκnn), hmassV, ENNReal.ofReal_one]
  · intro F
    have hm : Measurable (fun y => ENNReal.ofReal (κ (-y))) :=
      (hκ.comp continuous_neg).measurable.ennreal_ofReal
    change (∫ y, F y ∂volume.withDensity (fun y => ENNReal.ofReal (κ (-y)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      convolution_lsmul_swap]
    simp only [ENNReal.toReal_ofReal (hκnn _), zero_sub]
    rfl

end SpontaneousStochasticity.Reinsert
