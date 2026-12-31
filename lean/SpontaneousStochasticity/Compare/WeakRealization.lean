module

public import SpontaneousStochasticity.Compare.Translation
public import SpontaneousStochasticity.Grad.Realization

/-! # Weak convergence through stationary realization

The law of a sample shifted by an independent spatial point is again
the shell law. This makes realization on each normalized finite
spatial window a linear isometry on L².
-/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization Grad MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparison_measurePreserving_realization (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η] :
    MeasurePreserving (Function.uncurry (shellRealization (id : ShellSequence d → _)))
      (P.toMeasure.prod η) P.toMeasure := by
  refine ⟨measurable_shellRealization measurable_id, ?_⟩
  rw [map_shell_shift_prod hP η, measure_univ, one_smul]

/-- Pull a stationary L² observable back to the product with a probability
measure on the spatial variable. -/
noncomputable def comparisonRealizationLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hP : ShellLaw d gamma cstar P) (η : Measure (Vec d)) [IsProbabilityMeasure η] :
    Lp E 2 P.toMeasure →ₗᵢ[ℝ] Lp E 2 (P.toMeasure.prod η) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (comparison_measurePreserving_realization hP η)

/-- The pullback is represented by the jointly measurable stationary realization. -/
theorem ae_comparisonRealizationLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hP : ShellLaw d gamma cstar P) (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (f : Lp E 2 P.toMeasure) :
    (⇑(comparisonRealizationLp hP η f) : ShellSequence d × Vec d → E) =ᵐ[P.toMeasure.prod η]
      Function.uncurry (shellRealization (⇑f)) :=
  Lp.coeFn_compMeasurePreserving f (comparison_measurePreserving_realization hP η)

/-- Weak L² convergence survives stationary realization on any normalized
finite spatial window. -/
theorem comparisonRealizationLp_weak_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hP : ShellLaw d gamma cstar P) (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (f : ℕ → Lp E 2 P.toMeasure) (z : Lp E 2 P.toMeasure)
    (hf : ∀ L : Lp E 2 P.toMeasure →L[ℝ] ℝ,
      Tendsto (fun n => L (f n)) atTop (𝓝 (L z)))
    (A : Lp E 2 (P.toMeasure.prod η)) :
    Tendsto (fun n => ⟪A, comparisonRealizationLp hP η (f n)⟫_ℝ) atTop
      (𝓝 ⟪A, comparisonRealizationLp hP η z⟫_ℝ) :=
  hf ((innerSL ℝ A).comp (comparisonRealizationLp hP η).toContinuousLinearMap)

/-- The probability-space weak limit can be tested after realization
against any jointly square-integrable scalar test. -/
theorem comparison_spatial_test_weak_tendsto
    (hP : ShellLaw d gamma cstar P) (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (f : ℕ → Lp ℝ 2 P.toMeasure) (z : Lp ℝ 2 P.toMeasure)
    (hf : ∀ L : Lp ℝ 2 P.toMeasure →L[ℝ] ℝ,
      Tendsto (fun n => L (f n)) atTop (𝓝 (L z)))
    {A : ShellSequence d × Vec d → ℝ} (hA : MemLp A 2 (P.toMeasure.prod η)) :
    Tendsto (fun n => ∫ q, A q * shellRealization (⇑(f n)) q.1 q.2 ∂(P.toMeasure.prod η))
      atTop (𝓝 (∫ q, A q * shellRealization (⇑z) q.1 q.2 ∂(P.toMeasure.prod η))) := by
  let a := hA.toLp A
  have he (v : Lp ℝ 2 P.toMeasure) :
      ⟪a, comparisonRealizationLp hP η v⟫_ℝ =
        ∫ q, A q * shellRealization (⇑v) q.1 q.2 ∂(P.toMeasure.prod η) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, ae_comparisonRealizationLp hP η v] with q h₁ h₂
    change a q = A q at h₁
    rw [h₁, h₂, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  simpa only [he] using comparisonRealizationLp_weak_tendsto hP η f z hf a

end SpontaneousStochasticity.Compare
