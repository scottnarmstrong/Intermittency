module

public import SpontaneousStochasticity.Viscous.Exist.Representative
public import SpontaneousStochasticity.Viscous.Exist.Occupation
public import SpontaneousStochasticity.Viscous.Live.Process
public import SpontaneousStochasticity.Viscous.Markov.Law
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Viscous.Exist.Compact
import SpontaneousStochasticity.Viscous.Exist.Transport
import SpontaneousStochasticity.Viscous.Markov.Restart
import SpontaneousStochasticity.Viscous.Kernel.Identification
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-!
# The cube characterization under descent to Euclidean paths

The map identity along the live embedding transfers the compactified
occupation and the exit moment. The continuous representative then
restricts to the closed cube in the predicate.
-/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form DivergenceFormProcess.LiveRestriction
open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (hd : 2 ≤ d)

private theorem viscous_liveLaw_reembeds (x : Vec d) :
    letI := (viscousOnePointRegular hgamma j nu hd).metricSpace
    letI := (viscousOnePointRegular hgamma j nu hd).completeSpace
    (livePathLaw (viscousOnePointRegular hgamma j nu hd) x).toMeasure.map
        (pathPostcomp (liveEmbedding (Vec d))) =
      viscousOnePointProcess hgamma j nu hd (x : OnePoint (Vec d)) :=
  livePathLaw_map_livePath (viscousOnePointRegular hgamma j nu hd)
    (viscous_kernel_identification hgamma j nu hd).1 x

/-- The descended viscous law has finite mean exit time from each centered cube. -/
theorem viscous_lintegral_exitTime_lt_top (z : Vec d) {r : ℝ} (hr : 0 < r)
    {x : Vec d} (hx : x ∈ openCube z r) :
    (∫⁻ w, ContinuousPath.exitTime (openCube z r) w
      ∂(livePathLaw (viscousOnePointRegular hgamma j nu hd) x).toMeasure) < ⊤ := by
  let μ := (livePathLaw (viscousOnePointRegular hgamma j nu hd) x).toMeasure
  change (∫⁻ w, ContinuousPath.exitTime (openCube z r) w ∂μ) < ⊤
  rw [← viscous_lintegral_exitTime_map_liveEmbedding (openCube z r) μ livePath_measurableEmbedding,
    viscous_liveLaw_reembeds hgamma j nu hd x]
  exact viscous_compact_lintegral_exitTime_lt_top hgamma j nu hd z hr hx

/-- The continuous Dirichlet representative gives the real occupation
expectation for every nonnegative discount and signed bounded continuous load. -/
theorem viscousCubeRep_eq_integral (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) (f : openCube z r →ᵇ ℝ)
    (x : Vec d) (hx : x ∈ openCube z r) :
    viscousCubeRep hgamma j nu hd z hr lam hlam (extendCubeDatum (openCube z r) f)
      (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f) x =
      ∫ w, cubeOccupation (openCube z r) lam f w
        ∂(livePathLaw (viscousOnePointRegular hgamma j nu hd) x).toMeasure := by
  let := (viscousOnePointRegular hgamma j nu hd).metricSpace
  let := (viscousOnePointRegular hgamma j nu hd).completeSpace
  have hoff : ∀ y ∉ openCube z r, extendCubeDatum (openCube z r) f y = 0 := by
    intro y hy
    rw [extendCubeDatum_apply, dite_eq_right hy]
  calc
    _ = ∫ w, occupationIntegral (((↑) : Vec d → OnePoint (Vec d)) '' openCube z r) lam
        (onePointRealExtension (extendCubeDatum (openCube z r) f)) w
        ∂(viscousOnePointProcess hgamma j nu hd (x : OnePoint (Vec d))) :=
      viscousCubeRep_eq_compact_integral hgamma j nu hd z hr lam hlam
        (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f) hoff hx
    _ = _ := by
      rw [← viscous_liveLaw_reembeds hgamma j nu hd x]
      exact viscous_integral_occupationIntegral_map_liveEmbedding (openCube z r) lam _
        (livePathLaw (viscousOnePointRegular hgamma j nu hd) x).toMeasure livePath_measurableEmbedding

/-- The descended viscous laws satisfy the killed-resolvent characterization. -/
theorem livePathLaw_isViscousPathFamily :
    IsViscousPathFamily hgamma j nu (livePathLaw (viscousOnePointRegular hgamma j nu hd)) := by
  have hMarkov := livePathLaw_isStrongMarkov (viscousOnePointRegular hgamma j nu hd)
    (viscous_kernel_identification hgamma j nu hd).1
  refine ⟨⟨_, hMarkov⟩, fun z r hr => ⟨fun x hx => ?_, fun lam hlam f => ?_⟩⟩
  · exact viscous_lintegral_exitTime_lt_top hgamma j nu hd z hr hx
  · let Q := openCube z r
    let V := viscousCubeRep hgamma j nu hd z hr lam hlam (extendCubeDatum Q f)
      (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
    let v : C(closure Q, ℝ) := V.comp ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨hV₀, u, hu, hweak⟩ := viscousCubeRep_spec hgamma j nu hd z hr lam hlam
      (extendCubeDatum Q f) (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
    refine ⟨u, v, fun x hx => hV₀ x hx, ?_, ?_, fun x hx => ?_⟩
    · filter_upwards [hu] with x hx _
      exact hx
    · rw [funext (viscousAnalyticData_a hgamma j nu hd)] at hweak
      refine IsScalarForcedWeakSolution.congr_datum hweak ?_
      filter_upwards with x
      rw [extendCubeDatum_apply]
    · change V x = _
      rw [viscousCubeRep_eq_integral hgamma j nu hd z hr lam hlam f x hx]
      apply integral_congr_ae
      filter_upwards with w
      simp only [cubeOccupation, occupationIntegral, extendCubeDatum_apply]

end

end SpontaneousStochasticity.Viscous
