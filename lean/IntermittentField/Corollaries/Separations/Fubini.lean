module

public import Mathlib.MeasureTheory.Integral.Prod

/-! # Reversing a triple integral of a bounded jointly measurable function -/

public section

open MeasureTheory

namespace IntermittentField

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {η : Measure γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure η] {f : α → β → γ → ℝ} {C : ℝ}

private theorem crsepn_integrable {δ : Type*} [MeasurableSpace δ] (κ : Measure δ)
    [IsFiniteMeasure κ] {g : δ → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    Integrable g κ :=
  Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ by
    simpa using hb x)

/-- `∫_a ∫_b ∫_c f = ∫_c ∫_b ∫_a f` for a bounded jointly measurable `f` on probability spaces. -/
theorem crsepn_fubini (hf : Measurable fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2)
    (hC : ∀ a b c, |f a b c| ≤ C) :
    ∫ a, ∫ b, ∫ c, f a b c ∂η ∂ν ∂μ = ∫ c, ∫ b, ∫ a, f a b c ∂μ ∂ν ∂η := by
  have h1 : ∀ a, ∫ b, ∫ c, f a b c ∂η ∂ν = ∫ c, ∫ b, f a b c ∂ν ∂η := fun a ↦
    integral_integral_swap (crsepn_integrable (ν.prod η) (hf.comp
      (measurable_const.prodMk measurable_id)) fun p ↦ hC _ _ _)
  have h2 : ∀ c, ∫ a, ∫ b, f a b c ∂ν ∂μ = ∫ b, ∫ a, f a b c ∂μ ∂ν := fun c ↦
    integral_integral_swap (crsepn_integrable (μ.prod ν) (hf.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) fun p ↦ hC _ _ _)
  have hm : Measurable fun q : α × γ ↦ ∫ b, f q.1 b q.2 ∂ν := by
    have : Measurable fun q : (α × γ) × β ↦ f q.1.1 q.2 q.1.2 := hf.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (this.stronglyMeasurable.integral_prod_right').measurable
  simp_rw [h1]
  have hbd : ∀ q : α × γ, |∫ b, f q.1 b q.2 ∂ν| ≤ C := fun q ↦ by
    calc |∫ b, f q.1 b q.2 ∂ν| ≤ ∫ b, |f q.1 b q.2| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ b, C ∂ν := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const C) (Filter.Eventually.of_forall fun b ↦ hC _ _ _)
      _ = C := by simp
  rw [integral_integral_swap (f := fun a c ↦ ∫ b, f a b c ∂ν) (crsepn_integrable (μ.prod η)
    (g := Function.uncurry fun a c ↦ ∫ b, f a b c ∂ν) hm hbd)]
  simp_rw [h2]

/-- `c ↦ ∫_b ∫_a f a b c` is measurable. -/
theorem crsepn_measurable_integral (hf : Measurable fun p : α × β × γ ↦ f p.1 p.2.1 p.2.2) :
    Measurable fun c ↦ ∫ b, ∫ a, f a b c ∂μ ∂ν := by
  have h1 : Measurable fun q : (γ × β) × α ↦ f q.2 q.1.2 q.1.1 :=
    hf.comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst)))
  have h2 : Measurable fun q : γ × β ↦ ∫ a, f a q.2 q.1 ∂μ :=
    (h1.stronglyMeasurable.integral_prod_right').measurable
  exact (h2.stronglyMeasurable.integral_prod_right').measurable

end IntermittentField
