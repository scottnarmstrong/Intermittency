module

public import ScalarMultifractal.One.Diff.Moments.Copy
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Common.SubGaussian.Cond.Law
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Exponents.Maximal.Sigma

/-! # Shells near a window and the exterior σ-algebra (Section 14.2, Step 2c)

Source: `sections/14b-one.tex:304`. The shells of scale at most `l` in a set at distance `√d 3^l` from
`ℝ^d ∖ Q` are independent of `𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q)`, also for the completed law. A variable
bounded by `G V`, with `G` measurable for `𝒢` and `V` independent of `𝒢`, has a conditional mean given
`𝒢` of at most `G E[V]`. -/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling AnomalousScaling.Root
open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

/-- If `F ≤ G V` with `G` measurable for `𝒢` and `V` independent of `𝒢`, then
`E[F | 𝒢] ≤ G E[V]`. -/
theorem condLExp_le_mul_of_indep {Ω : Type*} {𝒢 m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ m₀) {F G V : Ω → ℝ≥0∞} (hG : Measurable[𝒢] G)
    (hV : Measurable[m₀] V) (hind : Indep 𝒢 (MeasurableSpace.comap V inferInstance) μ)
    (hF : ∀ᵐ ω ∂μ, F ω ≤ G ω * V ω) :
    ∀ᵐ ω ∂μ, condLExp 𝒢 μ F ω ≤ G ω * ∫⁻ η, V η ∂μ := by
  have hf : Measurable[𝒢.prod inferInstance] fun q : Ω × ℝ≥0∞ ↦ G q.1 * q.2 :=
    (hG.comp (@measurable_fst Ω ℝ≥0∞ 𝒢 _)).mul (@measurable_snd Ω ℝ≥0∞ 𝒢 _)
  filter_upwards [SubGaussian.condLExp_comp_of_indep (μ := μ) (m := 𝒢) (mΩ := m₀) h𝒢 hV hind hf,
    condLExp_mono (mΩ := 𝒢) (P := μ) (X := F) (Y := fun ω ↦ G ω * V ω) hF] with ω h1 h2
  exact h2.trans (h1.trans (lintegral_const_mul _ hV)).le

variable {d : ℕ}

/-- The shells of scale at most `l` in `U` are independent of `𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q)`, for the
completed law, when `U` is at distance `√d 3^l` from `ℝ^d ∖ Q`. -/
theorem indep_exterior (M : ABKModel d) (hrange : PointRangeDependence M) (l : ℤ)
    {U Q : Set (Vec d)} (hU : MeasurableSet U) (hQ : MeasurableSet Q)
    (hdist : ∀ x ∈ U, ∀ x' ∈ Qᶜ, Real.sqrt d * (3 : ℝ) ^ l ≤ vecNorm (x - x')) :
    @Indep _ (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (sigmaLE M l U) (completedSigma M) (completedLaw M) :=
  (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1
    (IntermittentField.exmax_indep_sigma M hrange l hU hQ.compl hdist).symm)

end ScalarMultifractal.One.Diff.Moments
