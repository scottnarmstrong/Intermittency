module

public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.LiveRestrictionMarginals
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.OnePointRealExtension

/-!
# Transport along the live path embedding

The first exit and the real occupation are preserved by composition with
the live state embedding. The pathwise equalities pass to integrals under
the pushforward measure.
-/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form DivergenceFormProcess.LiveRestriction
open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- The time of first exit agrees under live embedding on each path. -/
private theorem viscous_exitTime_liveEmbedding {d : ℕ} (Q : Set (Vec d))
    (w : ContinuousPath (Vec d)) :
    ContinuousPath.exitTime (((↑) : Vec d → OnePoint (Vec d)) '' Q)
      (pathPostcomp (liveEmbedding (Vec d)) w) = ContinuousPath.exitTime Q w := by
  change ContinuousPath.exitTime ((liveEmbedding (Vec d)) '' Q)
    (pathPostcomp (liveEmbedding (Vec d)) w) = ContinuousPath.exitTime Q w
  exact exitTime_image_pathPostcomp (liveEmbedding (Vec d)) injective_liveCoe Q w

/-- The real occupation is unchanged by live embedding of both path and load. -/
private theorem viscous_occupationIntegral_liveEmbedding {d : ℕ} (Q : Set (Vec d))
    (lam : ℝ) (F : Vec d → ℝ) (w : ContinuousPath (Vec d)) :
    occupationIntegral (((↑) : Vec d → OnePoint (Vec d)) '' Q) lam (onePointRealExtension F)
      (pathPostcomp (liveEmbedding (Vec d)) w) = occupationIntegral Q lam F w := by
  rw [occupationIntegral, occupationIntegral, viscous_exitTime_liveEmbedding]
  simp only [pathPostcomp_apply, liveEmbedding_apply, onePointRealExtension_coe]

/-- A pushforward along the live path embedding preserves the first moment
of the exit time. -/
theorem viscous_lintegral_exitTime_map_liveEmbedding {d : ℕ} (Q : Set (Vec d))
    (μ : Measure (ContinuousPath (Vec d)))
    (hembed : MeasurableEmbedding (pathPostcomp (liveEmbedding (Vec d)))) :
    (∫⁻ w, ContinuousPath.exitTime (((↑) : Vec d → OnePoint (Vec d)) '' Q) w
      ∂(μ.map (pathPostcomp (liveEmbedding (Vec d))))) =
      ∫⁻ w, ContinuousPath.exitTime Q w ∂μ := by
  rw [hembed.lintegral_map]
  exact lintegral_congr (viscous_exitTime_liveEmbedding Q)

/-- A pushforward along the live path embedding preserves the expectation
of the real occupation. -/
theorem viscous_integral_occupationIntegral_map_liveEmbedding {d : ℕ} (Q : Set (Vec d))
    (lam : ℝ) (F : Vec d → ℝ) (μ : Measure (ContinuousPath (Vec d)))
    (hembed : MeasurableEmbedding (pathPostcomp (liveEmbedding (Vec d)))) :
    (∫ w, occupationIntegral (((↑) : Vec d → OnePoint (Vec d)) '' Q) lam (onePointRealExtension F) w
      ∂(μ.map (pathPostcomp (liveEmbedding (Vec d))))) =
      ∫ w, occupationIntegral Q lam F w ∂μ := by
  rw [hembed.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall (viscous_occupationIntegral_liveEmbedding Q lam F))

end

end SpontaneousStochasticity.Viscous
