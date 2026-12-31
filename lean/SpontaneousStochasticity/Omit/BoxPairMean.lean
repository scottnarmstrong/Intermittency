module

public import SpontaneousStochasticity.Omit.GradientAveraging
public import SpontaneousStochasticity.Omit.PairMean
import SpontaneousStochasticity.Omit.SpatialMoment
import SpontaneousStochasticity.FractionalNecas.OpenCube

/-! # The finite-box covariance in the comparison-field main term -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad FractionalNecas
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal InnerProductSpace

/-- On the actual comparison cube the covariance error is the product
of the comparison oscillation bound and the order-two gradient bound. -/
theorem omission_box_slope_pair_error {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (n : ℤ)
    (p q : ShellGradientL2 P) {V : ShellSequence d → ℝ} (hV : MemLp V 2 P.toMeasure)
    (h : ∀ᵐ ω ∂P.toMeasure,
      normalizedL2On (openCube (0 : Vec d) ((3 : ℝ) ^ n))
        (fun x => ‖shellRealization p ω x - omissionBoxAverage hP n p ω‖) ≤ V ω) :
    ENNReal.ofReal |⟪omissionBoxAverage hP n p, omissionBoxAverage hP n q⟫_ℝ - ⟪p, q⟫_ℝ| ≤
      eLpNorm V 2 P.toMeasure * eLpNorm q 2 P.toMeasure := by
  let r := (3 : ℝ) ^ n
  let Q := openCube (0 : Vec d) r
  let η := normalizedVolumeMeasureOn Q
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : volume Q = ENNReal.ofReal (r ^ d) := Classical.volume_openCube_side _ hr
  let : IsProbabilityMeasure η := isProbabilityMeasure_normalizedVolumeMeasureOn
    (by rw [hQ]; exact ENNReal.ofReal_pos.mpr (pow_pos hr _))
    (hQ.trans_ne ENNReal.ofReal_ne_top)
  have he (f : ShellGradientL2 P) : omissionStationaryAverage hP η f = omissionBoxAverage hP n f := by
    apply Lp.ext
    exact (omissionStationaryAverage_ae hP η f).trans (omission_box_average_integral_ae hP n f).symm
  have hη : η = necasCubeMeasure (0 : Vec d) r := by
    rw [necas_cube_measure_eq_restrict _ hr]
    change (volume Q)⁻¹ • volume.restrict Q = _
    rw [hQ, ENNReal.ofReal_inv_of_pos (pow_pos hr _)]
  have he' : ∀ᵐ ω ∂P.toMeasure, (fun x => shellRealization p ω x - omissionStationaryAverage hP η p ω) =
      fun x => shellRealization p ω x - omissionBoxAverage hP n p ω := ae_of_all _ fun ω => by rw [he p]
  have hm := ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable p).measurable (Lp.memLp p) η
  have hs : ∀ᵐ ω ∂P.toMeasure, let f := fun x => shellRealization p ω x - omissionStationaryAverage hP η p ω
      MemLp f 2 η ∧ eLpNorm f 2 η ≤ ‖V ω‖ₑ := by
    filter_upwards [h, hm, he'] with ω ho hp hh
    dsimp only
    rw [hh]
    have hF : MemLp (fun x => shellRealization p ω x - omissionBoxAverage hP n p ω) 2 η :=
      hp.sub (memLp_const (omissionBoxAverage hP n p ω))
    refine ⟨hF, ?_⟩
    rw [hη] at hF ⊢
    rw [← Energy.block_normalizedL2On_eq_eLpNorm 0 hr hF, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ho.trans (le_abs_self _))
  have H := omission_comparison_slope_pair_error hP η p q hV hs
  simpa only [he p, he q] using H

end SpontaneousStochasticity.Omit
