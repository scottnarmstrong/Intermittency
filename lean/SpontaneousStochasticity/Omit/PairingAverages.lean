module

public import SpontaneousStochasticity.Omit.SignedOrientation
public import SpontaneousStochasticity.Omit.GradientAveraging
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms
import Mathlib.MeasureTheory.Function.L2Space

/-! # The spatial probability measures and readout of the box slopes -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat Blocks
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal InnerProductSpace

/-- At each positive triadic side length the centered volume average
uses a probability measure. -/
theorem omission_normalized_cube_prob (d : ℕ) (n : ℤ) :
    IsProbabilityMeasure (normalizedVolumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ n))) := by
  apply isProbabilityMeasure_normalizedVolumeMeasureOn
  · rw [Classical.volume_openCube_side _ (by positivity)]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_ne_top

/-- On the centered cube the spatial weighted integral is the
normalized volume average, for every real integrand. -/
theorem omission_integral_window_eq {d : ℕ} (n : ℤ) (f : Vec d → ℝ) :
    ∫ x, f x ∂normalizedVolumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ n)) =
      volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ n)) f :=
  integral_normalizedVolumeMeasureOn _ _

/-- Both signs used by the expansion agree with the canonical pair
of stationary corrections for the original skew and its negative. -/
theorem omission_signed_correction_eq {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hk : IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (adjoint : Bool) :
    stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e =
      if adjoint then stationaryCorrection hP (stationarySkewField_neg hk) ν e else
        stationaryCorrection hP hk ν e := by
  let F := stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e
  have H := stationaryCorrection_spec hP (omission_signed_stationary_skew hk adjoint) ν e
  change IsShellStationaryGradient P
    (fun ω => ν.1 • (1 : Mat d) + (if adjoint then -1 else 1 : ℝ) • κ ω 0) e F at H
  change F = _
  cases adjoint
  · simp only [Bool.false_eq_true, ite_false, one_smul] at H ⊢
    exact (existsUnique_stationaryCorrection hP hk ν e).unique H (stationaryCorrection_spec hP hk ν e)
  · simp only [ite_true, neg_one_smul] at H ⊢
    exact (existsUnique_stationaryCorrection hP (stationarySkewField_neg hk) ν e).unique H
      (stationaryCorrection_spec hP (stationarySkewField_neg hk) ν e)

/-- Full spatial slopes average to the preserved affine direction
plus the box-averaged comparison correction. -/
theorem omission_full_slope_integral_ae {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (b : ℤ) (e : Vec d) (G : ShellGradientL2 P) :
    let η := normalizedVolumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ b))
    let g := fun ω => HilbertVec.ofVec e + G ω
    (fun ω => ∫ y, shellRealization g ω y ∂η) =ᵐ[P.toMeasure]
      fun ω => HilbertVec.ofVec e + omissionBoxAverage hP b G ω := by
  intro η g
  let : IsProbabilityMeasure η := omission_normalized_cube_prob d b
  filter_upwards [omission_box_average_integral_ae hP b G,
    ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable G).measurable (Lp.memLp G) η] with ω hω hG
  change (∫ y, HilbertVec.ofVec e + shellRealization G ω y ∂η) = _
  rw [integral_add (integrable_const _) (hG.integrable one_le_two), integral_const, probReal_univ, one_smul, hω]

/-- The expected dot product of the actual box slopes is the L²
pairing of their stationary full-gradient representatives. -/
theorem omission_box_slope_inner {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (b : ℤ) (e : Vec d) (G H : ShellGradientL2 P) :
    let p := fun ω => (HilbertVec.ofVec e + omissionBoxAverage hP b G ω).toVec
    let q := fun ω => (HilbertVec.ofVec e + omissionBoxAverage hP b H ω).toVec
    (∫ ω, vecDot (p ω) (q ω) ∂P.toMeasure) =
      ⟪stationaryFullGradient P e (omissionBoxAverage hP b G),
        stationaryFullGradient P e (omissionBoxAverage hP b H)⟫_ℝ := by
  intro p q
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_stationaryFullGradient_apply e (omissionBoxAverage hP b G),
    ae_stationaryFullGradient_apply e (omissionBoxAverage hP b H)] with ω hω hω'
  rw [hω, hω', HilbertVec.inner_def]

end SpontaneousStochasticity.Omit
