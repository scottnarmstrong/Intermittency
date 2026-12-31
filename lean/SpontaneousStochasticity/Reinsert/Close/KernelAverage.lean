module

public import SpontaneousStochasticity.Grad.Realization
public import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Integrability and representative changes for mollified fluxes -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad
open scoped ENNReal

/-- A continuous coefficient acts integrably on an integrable gradient on
a kernel carried by a compact set. -/
theorem reinsertion_kernel_flux_integrable {d : ℕ} {η : Measure (Vec d)}
    {S : Set (Vec d)} (hS : IsCompact S) (hη : ∀ᵐ x ∂η, x ∈ S)
    {A : Vec d → Mat d} (hA : Continuous A) {u : Vec d → HilbertVec d}
    (hu : Integrable u η) :
    Integrable (fun x => matToHilbertOperator d (A x) (u x)) η := by
  let L := fun x => matToHilbertOperator d (A x)
  have hc : Continuous L := (matToHilbertOperator d).continuous.comp hA
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  have hm : AEStronglyMeasurable (fun x => L x (u x)) η :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  refine (hu.norm.const_mul (max C 0)).mono' hm ?_
  filter_upwards [hη] with x hx
  exact ((L x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _))

/-- The probability kernel of a nonnegative compactly supported weight
uses its ordinary integral and can be restricted to any set containing
its support. -/
theorem reinsertion_weighted_kernel_on {d : ℕ} (k : Vec d → ℝ)
    (hk : Continuous k) (hkn : ∀ x, 0 ≤ k x)
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) (hks : tsupport k ⊆ Q) :
    let η := volume.withDensity (fun x => ENNReal.ofReal (k x))
    (∀ᵐ x ∂η, x ∈ tsupport k) ∧
      ∀ f : Vec d → HilbertVec d,
        (∫ x, f x ∂η) = ∫ x in Q, k x • f x := by
  intro η
  have hm := hk.measurable.ennreal_ofReal
  refine ⟨(ae_withDensity_iff hm).2 ?_, fun f => ?_⟩
  · exact Filter.Eventually.of_forall fun x hx => subset_tsupport _ (by
      intro hx₀
      simp [hx₀] at hx)
  · change (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (k x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_indicator hQ]
    apply congrArg (fun g : Vec d → HilbertVec d => ∫ x, g x)
    funext x
    rw [ENNReal.toReal_ofReal (hkn x)]
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hks h)), zero_smul]

/-- A sample-space equality of representatives can be used under any
finite stationary averaging kernel. -/
theorem reinsertion_kernel_average_congr {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (η : Measure (Vec d)) [SFinite η] {f g : ShellSequence d → HilbertVec d}
    (he : f =ᵐ[P.toMeasure] g) :
    (fun ω => ∫ y, shellRealization f ω y ∂η) =ᵐ[P.toMeasure]
      fun ω => ∫ y, shellRealization g ω y ∂η := by
  apply Filter.Eventually.mono
    (Measure.ae_ae_eq_of_ae_eq_uncurry (ae_shellRealization_congr hP η he))
  exact fun _ => integral_congr_ae

end SpontaneousStochasticity.Reinsert
