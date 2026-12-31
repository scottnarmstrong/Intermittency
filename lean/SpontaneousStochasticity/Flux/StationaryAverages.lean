module

public import SpontaneousStochasticity.Ergodic.ShellLimits
public import SpontaneousStochasticity.Flux.WeakGradient
public import Homogenization.Ambient.Euclidean
import SpontaneousStochasticity.Ergodic.Weighted
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.Density

/-!
# Stationary moment and weak gradient limits

The unit-cell normalization identifies the bound from the ergodic moment
limit with the ordinary Hilbert (L²) norm.
-/

public section

namespace SpontaneousStochasticity.Flux

open Algsuperdiff.Frozen.Assumptions SpontaneousStochasticity.Ergodic Filter
open Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

local notation "Q₀" => openCube (0 : Vec d) 1
local notation "τ" => fun z => ShellField.translateSequence (latticeCast z)

/-- The ergodic moment on the unit cube in rescaled coordinates. -/
theorem ae_tendsto_flux_moment (hP : ShellLaw d gamma cstar P)
    (herg : ∀ s : Set (ShellSequence d), MeasurableSet s →
      (∀ z : Fin d → ℤ, (τ z) ⁻¹' s =ᵐ[P.toMeasure] s) →
      EventuallyEmptyOrUniv s (ae P.toMeasure))
    {F : ShellSequence d → Vec d → Vec d} (hF : Measurable (Function.uncurry F))
    (hs : IsLatticeStationary τ F) {q : ℝ} (hq : 0 < q)
    (hi : MemLp (fun p : ShellSequence d × Vec d => HilbertVec.ofVec (F p.1 p.2))
      (ENNReal.ofReal q) (P.toMeasure.prod (volume.restrict Q₀))) :
    ∀ᵐ ω ∂P.toMeasure,
      Tendsto (fun R : ℝ => ∫ x in Q₀, euclideanNorm (F ω (R • x)) ^ q)
        atTop (nhds (stationaryMean P.toMeasure (fun ω x => euclideanNorm (F ω x) ^ q))) := by
  let f (ω : ShellSequence d) (x : Vec d) := euclideanNorm (F ω x) ^ q
  have he : Continuous (fun x : Vec d => euclideanNorm x) := by
    simp_rw [euclideanNorm_eq_norm_ofVec]
    exact (HilbertVec.continuousLinearEquivVec d).symm.continuous.norm
  have hf : Measurable (Function.uncurry f) :=
    (he.measurable.comp hF).pow_const q
  have hsf : IsLatticeStationary τ f := fun ω x z =>
    congrArg (fun v => euclideanNorm v ^ q) (hs ω x z)
  have hif : Integrable (Function.uncurry f) (P.toMeasure.prod (volume.restrict Q₀)) := by
    have h := memLp_one_iff_integrable.mp
      (hi.norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top)
    change Integrable (fun p : ShellSequence d × Vec d => euclideanNorm (F p.1 p.2) ^ q) _
    simpa only [euclideanNorm_eq_norm_ofVec, ENNReal.toReal_ofReal hq.le] using h
  have hQ := Trace.trace_openCube_domain (0 : Vec d) 1
  have hvol : volume.real Q₀ = 1 := by
    rw [measureReal_def, Classical.volume_openCube_side _ zero_lt_one]
    simp
  simpa only [hvol, one_smul, f] using
    (ae_tendsto_stationary_rescaledIntegral
      (fun z => shellLaw_measurePreserving_translate hP (latticeCast z))
      shellLattice_translate_add herg hf.stronglyMeasurable hsf hif hQ.isOpen
      (by rw [Classical.openCube_eq_supBall (0 : Vec d) zero_lt_one]; exact Metric.isBounded_ball))

private theorem flux_norm_sq_eq_integral {G : Vec d → Vec d} (hG : MemVectorL2 Q₀ G) :
    ‖toHilbertVectorL2OfVecField hG‖ ^ 2 = ∫ x in Q₀, euclideanNorm (G x) ^ (2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_toHilbertVectorL2OfVecField_eq_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change vecDot (G x) (G x) = euclideanNorm (G x) ^ (2 : ℝ)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, euclideanNorm_sq, vecNormSq]

/-- On one event where the field is locally in (L²), the rescaled gradients
are eventually bounded in (L²) and converge weakly to zero. -/
theorem ae_flux_weakGradient (hP : ShellLaw d gamma cstar P)
    (herg : ∀ s : Set (ShellSequence d), MeasurableSet s →
      (∀ z : Fin d → ℤ, (τ z) ⁻¹' s =ᵐ[P.toMeasure] s) →
      EventuallyEmptyOrUniv s (ae P.toMeasure))
    {G : ShellSequence d → Vec d → Vec d} (hG : Measurable (Function.uncurry G))
    (hs : IsLatticeStationary τ G)
    (hm : MemLp (fun p : ShellSequence d × Vec d => HilbertVec.ofVec (G p.1 p.2))
      2 (P.toMeasure.prod (volume.restrict Q₀)))
    (hmean : stationaryMean P.toMeasure G = 0) :
    ∀ᵐ ω ∂P.toMeasure,
      ∀ (g : ℝ → Vec d → Vec d) (hg : ∀ R, MemVectorL2 Q₀ (g R)),
        (∀ R > 0, g R = fun x => G ω (R • x)) →
        (∃ M : ℝ, ∀ᶠ R in atTop, ‖toHilbertVectorL2OfVecField (hg R)‖ ≤ M) ∧
        ∀ L : HilbertVectorL2 Q₀ →L[ℝ] ℝ,
          Tendsto (fun R => L (toHilbertVectorL2OfVecField (hg R))) atTop (nhds 0) := by
  have hmoment := ae_tendsto_flux_moment hP herg hG hs (q := 2) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hm)
  have hi : Integrable (Function.uncurry G) (P.toMeasure.prod (volume.restrict Q₀)) := by
    have hQ := Trace.trace_openCube_domain (0 : Vec d) 1
    let : IsFiniteMeasure (volume.restrict Q₀) := hQ.isFiniteMeasure_restrict_volume
    let T := HilbertVec.continuousLinearEquivVec d
    exact (T.toContinuousLinearMap.comp_memLp' hm).integrable (by norm_num)
  have hcell := ae_stationary_triadic_cell_limits
    (fun z => shellLaw_measurePreserving_translate hP (latticeCast z))
    shellLattice_translate_add herg hG.stronglyMeasurable hs hi
  filter_upwards [hmoment, hcell] with ω hmω hcω
  intro g hg heq
  let m := stationaryMean P.toMeasure (fun ω x => euclideanNorm (G ω x) ^ (2 : ℝ))
  have hB := hmω.eventually (gt_mem_nhds (show m < |m| + 1 by linarith [le_abs_self m]))
  have hb : ∀ᶠ R in atTop, ‖toHilbertVectorL2OfVecField (hg R)‖ ≤ |m| + 1 := by
    filter_upwards [hB, eventually_gt_atTop (0 : ℝ)] with R hR hRp
    have hsq : ‖toHilbertVectorL2OfVecField (hg R)‖ ^ 2 =
        ∫ x in Q₀, euclideanNorm (G ω (R • x)) ^ (2 : ℝ) :=
      (flux_norm_sq_eq_integral (hg R)).trans (by rw [heq R hRp])
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [hsq, hR, abs_nonneg m, sq_nonneg |m|]
  refine ⟨⟨|m| + 1, hb⟩, tendsto_flux_weakGradient hg (by positivity) hb ?_⟩
  intro χ hχ hχs
  have hgi : ∀ᶠ R in (atTop : Filter ℝ), IntegrableOn (fun x => G ω (R • x)) Q₀ := by
    let : IsFiniteMeasure (volumeMeasureOn Q₀) :=
      (Trace.trace_openCube_domain (0 : Vec d) 1).isFiniteMeasure_restrict_volume
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [← heq R hR]
    exact (hg R).integrable (by norm_num)
  have hw := tendsto_weighted_of_triadic_cell_limits hgi hcω.1 hcω.2 hχ
    (hχs.uniformContinuous_of_continuous hχ)
  rw [hmean, smul_zero] at hw
  apply hw.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [heq R hR]

end SpontaneousStochasticity.Flux
