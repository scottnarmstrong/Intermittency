module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Variance bounds pass to bounded limits (09:8)

If `X_i → X₀` almost surely, all `X_i` are a.e. strongly measurable and bounded by `S`, and
`Var X_i ≤ c` along a countably generated filter, then `Var X₀ ≤ c` (bounded convergence applied to
`E X_i` and `E X_i²`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace IntermittentField

/-- A variance bound is stable under almost sure limits of uniformly bounded functions. -/
theorem zllnV_variance_le_of_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated]
    {X : ι → Ω → ℝ} {X₀ : Ω → ℝ} {S c : ℝ} (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i ω, |X i ω| ≤ S) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (X₀ ω)))
    (hv : ∀ᶠ i in l, variance (X i) μ ≤ c) : variance X₀ μ ≤ c := by
  have hm0 : AEMeasurable X₀ μ := aemeasurable_of_tendsto_metrizable_ae l hm hlim
  have hb0 : ∀ᵐ ω ∂μ, |X₀ ω| ≤ S := by
    filter_upwards [hlim] with ω h
    exact le_of_tendsto h.abs (Eventually.of_forall fun i ↦ hb i ω)
  have hL2 : ∀ i, MemLp (X i) 2 μ := fun i ↦
    MemLp.of_bound (hm i).aestronglyMeasurable S (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using hb i ω)
  have hL20 : MemLp X₀ 2 μ :=
    MemLp.of_bound hm0.aestronglyMeasurable S (hb0.mono fun ω h ↦ by
      simpa [Real.norm_eq_abs] using h)
  have h1 : Tendsto (fun i ↦ ∫ ω, X i ω ∂μ) l (𝓝 (∫ ω, X₀ ω ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ S)
      (Eventually.of_forall fun i ↦ (hm i).aestronglyMeasurable)
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hb i ω) (integrable_const _) hlim
  have h2 : Tendsto (fun i ↦ ∫ ω, (X i ω) ^ 2 ∂μ) l (𝓝 (∫ ω, (X₀ ω) ^ 2 ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ S ^ 2)
      (Eventually.of_forall fun i ↦ ((hm i).aestronglyMeasurable.pow 2))
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun ω ↦ by
        have := hb i ω
        simp only [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2) (integrable_const _)
      (hlim.mono fun ω h ↦ h.pow 2)
  have h3 : Tendsto (fun i ↦ variance (X i) μ) l (𝓝 (variance X₀ μ)) := by
    have e : ∀ {Y : Ω → ℝ}, MemLp Y 2 μ → variance Y μ = ∫ ω, (Y ω) ^ 2 ∂μ - (∫ ω, Y ω ∂μ) ^ 2 :=
      fun hY ↦ variance_eq_sub hY
    simp_rw [fun i ↦ e (hL2 i)]
    rw [e hL20]
    exact h2.sub (h1.pow 2)
  exact le_of_tendsto h3 hv

end IntermittentField
