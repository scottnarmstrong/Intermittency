module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-! # Conditional expectation of a parametric integral against an independent factor

`sections/07-pf-composition.tex:28`: if `U(·, x)` is `𝒢`-measurable and `V(·, x)` is independent of
`𝒢` for every `x`, then, by Fubini's theorem,
`E[∫ U(·,x) V(·,x) dμ(x) | 𝒢] = ∫ U(·,x) E[V(·,x)] dμ(x)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- **Conditional Fubini.** The integral is integrable and a.s. defined by an integrable integrand,
and, with `U` jointly `𝒢 ⊗ 𝓑`-measurable, `V` jointly measurable, `V(·, x)`
independent of `𝒢`, and `∫ E|U(x)| E|V(x)| dμ < ∞`. -/
theorem condExp_integral_mul_of_indep {U V : Ω → X → ℝ} (hV : Measurable (Function.uncurry V))
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    (hU : Measurable[𝒢.prod inferInstance] (Function.uncurry U))
    (hind : ∀ x, Indep (MeasurableSpace.comap (fun ω => V ω x) inferInstance) 𝒢 P)
    (hUi : ∀ x, Integrable (fun ω => U ω x) P) (hVi : ∀ x, Integrable (fun ω => V ω x) P)
    (hint : Integrable (fun x => (∫ ω, ‖U ω x‖ ∂P) * ∫ ω, ‖V ω x‖ ∂P) μ) :
    Integrable (fun ω => ∫ x, U ω x * V ω x ∂μ) P ∧
      (∀ᵐ ω ∂P, Integrable (fun x => U ω x * V ω x) μ) ∧
      P[fun ω => ∫ x, U ω x * V ω x ∂μ | 𝒢] =ᵐ[P]
        fun ω => ∫ x, U ω x * ∫ ω', V ω' x ∂P ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  have hU' : Measurable (Function.uncurry U) :=
    hU.mono (sup_le_sup (MeasurableSpace.comap_mono h𝒢) le_rfl) le_rfl
  have hUx (x : X) : Measurable[𝒢] (fun ω => U ω x) :=
    hU.comp (f := fun ω => (ω, x)) (measurable_id.prodMk measurable_const)
  have hUa (x : X) : Measurable (fun ω => U ω x) := (hUx x).mono h𝒢 le_rfl
  have hVa (x : X) : Measurable (fun ω => V ω x) :=
    hV.comp (measurable_id.prodMk measurable_const)
  have hIV (x : X) (f : Ω → ℝ) (hf : Measurable[𝒢] f) : IndepFun f (fun ω => V ω x) P :=
    indep_of_indep_of_le_left (hind x).symm hf.comap_le
  have hmul (x : X) (A : Set Ω) (hA : MeasurableSet[𝒢] A) :
      ∫ ω in A, U ω x * V ω x ∂P = (∫ ω in A, U ω x ∂P) * ∫ ω, V ω x ∂P := by
    have hI := hIV x (A.indicator fun ω => U ω x) ((hUx x).indicator hA)
    have := hI.integral_fun_mul_eq_mul_integral
      ((hUa x).indicator (h𝒢 _ hA)).aestronglyMeasurable (hVa x).aestronglyMeasurable
    simp only [← integral_indicator (h𝒢 _ hA), Set.indicator_mul_left] at this ⊢
    exact this
  have hnorm (x : X) : ∫ ω, ‖U ω x * V ω x‖ ∂P = (∫ ω, ‖U ω x‖ ∂P) * ∫ ω, ‖V ω x‖ ∂P := by
    have hI := (hIV x (fun ω => ‖U ω x‖) (measurable_norm.comp (hUx x))).comp measurable_id measurable_norm
    simp only [norm_mul]
    exact hI.integral_fun_mul_eq_mul_integral (hUa x).norm.aestronglyMeasurable
      (hVa x).norm.aestronglyMeasurable
  have hU'' : Measurable (fun p : Ω × X => U p.1 p.2) := hU'
  have hV'' : Measurable (fun p : Ω × X => V p.1 p.2) := hV
  have hvm : Measurable fun x => ∫ ω, V ω x ∂P := hV.stronglyMeasurable.integral_prod_left'.measurable
  have hUV : Measurable (fun p : Ω × X => U p.1 p.2 * V p.1 p.2) := hU''.mul hV''
  have hUv : Measurable (fun p : Ω × X => U p.1 p.2 * ∫ ω, V ω p.2 ∂P) :=
    hU''.mul (hvm.comp measurable_snd)
  have hF : Integrable (fun p : Ω × X => U p.1 p.2 * V p.1 p.2) (P.prod μ) := by
    refine (integrable_prod_iff' hUV.aestronglyMeasurable).2 ⟨ae_of_all _ fun x => ?_, ?_⟩
    · exact ((hIV x _ (hUx x)).integrable_mul (hUi x) (hVi x))
    · simpa only [hnorm] using hint
  have hG : Integrable (fun p : Ω × X => U p.1 p.2 * ∫ ω, V ω p.2 ∂P) (P.prod μ) := by
    refine (integrable_prod_iff' hUv.aestronglyMeasurable).2 ⟨ae_of_all _ fun x => (hUi x).mul_const (∫ ω, V ω x ∂P), ?_⟩
    refine hint.mono' hUv.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h1 : ∫ ω, ‖U ω x * ∫ ω, V ω x ∂P‖ ∂P =
          (∫ ω, ‖U ω x‖ ∂P) * ‖∫ ω, V ω x ∂P‖ := by
      simp only [norm_mul]
      exact integral_mul_const _ _
    rw [h1, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (integral_nonneg fun _ => norm_nonneg _)
  have hFi := hF.integral_prod_left
  have hGi := hG.integral_prod_left
  have hGm : StronglyMeasurable[𝒢] fun ω => ∫ x, U ω x * ∫ ω', V ω' x ∂P ∂μ := by
    have h1 : Measurable[𝒢.prod inferInstance] (fun p : Ω × X => U p.1 p.2 * ∫ ω, V ω p.2 ∂P) :=
      hU.mul (hvm.comp (@measurable_snd Ω X 𝒢 _))
    exact @StronglyMeasurable.integral_prod_right' Ω X ℝ 𝒢 _ μ _ _ _ _ h1.stronglyMeasurable
  refine ⟨hFi, hF.prod_right_ae, ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hFi (fun A _ _ => hGi.integrableOn)
    (fun A hA _ => ?_) hGm.aestronglyMeasurable).symm
  have hle : (P.restrict A).prod μ ≤ P.prod μ := Measure.prod_mono Measure.restrict_le_self le_rfl
  have e1 := integral_integral_swap (μ := P.restrict A) (ν := μ)
    (f := fun ω x => U ω x * V ω x) (hF.mono_measure hle)
  have e2 := integral_integral_swap (μ := P.restrict A) (ν := μ)
    (f := fun ω x => U ω x * ∫ ω', V ω' x ∂P) (hG.mono_measure hle)
  rw [e2, e1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [hmul x A hA, integral_mul_const]

end MatrixChaos
