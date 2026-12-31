module

public import SpontaneousStochasticity.Omit.StationaryAverage
public import SpontaneousStochasticity.Grad.SkewFieldFlux
public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Grad.BoundedSolve
public import Algsuperdiff.Section4.Provider.Regularity.FractionalPoincare
import SpontaneousStochasticity.Energy.MollifiedEquation
import SpontaneousStochasticity.Energy.FluxSquare
import SpontaneousStochasticity.Shell.Actions

/-! # Stationary averaging on the physical omission box -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open Homogenization MeasureTheory Grad Energy Interfaces.Energy Compare
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem omission_box_probability (d : ℕ) (n : ℤ) :
    IsProbabilityMeasure (normalizedVolumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ n))) := by
  have h : 0 < (3 : ℝ) ^ n := by positivity
  apply isProbabilityMeasure_normalizedVolumeMeasureOn
  · rw [Classical.volume_openCube_side _ h]
    exact ENNReal.ofReal_pos.mpr (pow_pos h _)
  · rw [Classical.volume_openCube_side _ h]
    exact ENNReal.ofReal_ne_top

/-- Average the realization over the centered open box of scale n. -/
noncomputable def omissionBoxAverage (hP : ShellLaw d gamma cstar P)
    (n : ℤ) (F : ShellGradientL2 P) : ShellGradientL2 P :=
  letI := omission_box_probability d n
  omissionStationaryAverage hP (normalizedVolumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ n))) F

/-- The box average belongs to the potential space or the orthogonal
complement whenever its input does. -/
theorem omissionBoxAverage_preserves (hP : ShellLaw d gamma cstar P)
    (n : ℤ) (F : ShellGradientL2 P) :
    let S := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
    (F ∈ S → omissionBoxAverage hP n F ∈ S) ∧ (F ∈ Sᗮ → omissionBoxAverage hP n F ∈ Sᗮ) := by
  let := omission_box_probability d n
  exact omissionStationaryAverage_preserves hP _ F

/-- The box average agrees almost surely with the volume average of the
stationary realization, on the coefficient's Vec carrier. -/
theorem omissionBoxAverage_toVec_ae (hP : ShellLaw d gamma cstar P)
    (n : ℤ) (F : ShellGradientL2 P) :
    ∀ᵐ ω ∂P.toMeasure, (omissionBoxAverage hP n F ω).toVec =
      volumeAverageVec (openCube (0 : Vec d) ((3 : ℝ) ^ n))
        (fun x => (shellRealization F ω x).toVec) := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  let η := normalizedVolumeMeasureOn Q
  let : IsProbabilityMeasure η := omission_box_probability d n
  have hQ : volume Q = ENNReal.ofReal (((3 : ℝ) ^ n) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  have hvol : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (hQ.trans_ne ENNReal.ofReal_ne_top)
  filter_upwards [omissionStationaryAverage_ae hP η F,
    ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable F).measurable (Lp.memLp F)
      (volume.restrict Q),
    ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable F).measurable (Lp.memLp F) η]
    with ω hω hvolω hηω
  let T := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  have hiv := T.integrable_comp ((hvolω.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl)
  have hiη := (hηω.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  change T (omissionStationaryAverage hP η F ω) = _
  rw [hω, ← T.integral_comp_comm hiη]
  exact integral_normalizedVolumeMeasureOn_eq_volumeAverageVec hiv

/-- The mean flux and the mean of its box average agree. -/
theorem omissionBoxAverage_integral (hP : ShellLaw d gamma cstar P)
    (n : ℤ) (F : ShellGradientL2 P) :
    (∫ ω, omissionBoxAverage hP n F ω ∂P.toMeasure) = ∫ ω, F ω ∂P.toMeasure := by
  let η := normalizedVolumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ n))
  let : IsProbabilityMeasure η := omission_box_probability d n
  let g := Function.uncurry (shellRealization (F : ShellSequence d → HilbertVec d))
  have hg : Integrable g (P.toMeasure.prod η) := (memLp_shellRealization (Lp.memLp F) hP η).integrable
    (by norm_num)
  calc
    _ = ∫ ω, ∫ x, g (ω, x) ∂η ∂P.toMeasure :=
      integral_congr_ae (omissionStationaryAverage_ae hP η F)
    _ = ∫ z, g z ∂P.toMeasure.prod η := (integral_prod _ hg).symm
    _ = ∫ x, ∫ ω, g (ω, x) ∂P.toMeasure ∂η := integral_prod_symm _ hg
    _ = _ := by
      have hh (x : Vec d) : (∫ ω, g (ω, x) ∂P.toMeasure) = ∫ ω, F ω ∂P.toMeasure := by
        have ht := Shell.measurePreserving_translate hP x
        change (∫ ω, F (ShellField.translateSequence x ω) ∂P.toMeasure) = _
        rw [← integral_map ht.measurable.aemeasurable
          (Lp.stronglyMeasurable F).aestronglyMeasurable, ht.map_eq]
      simp only [hh, integral_const, probReal_univ, one_smul]

/-- The actual stationary flux has an L² representative in the orthogonal
complement, using the order-64 normalized energy bound on a reference box. -/
theorem exists_omission_stationary_flux (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ) (e : Vec d) (F : ShellGradientL2 P) (n : ℤ)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hD : MemLp (fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ n))
      (blockGradientRealization e F ω)) 64 P.toMeasure) :
    ∃ J : ShellGradientL2 P,
      (J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
        shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω) ∧
      J ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ := by
  let Φ := shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)
  have hΦ := block_true_flux_memLp_two hP hκ ν σ hν hσ e F n hD
  refine ⟨hΦ.toLp Φ, hΦ.coeFn_toLp, ?_⟩
  rw [← Submodule.ker_starProjection]
  exact block_true_flux_projection_zero ν κ e F hF hΦ

end SpontaneousStochasticity.Omit
