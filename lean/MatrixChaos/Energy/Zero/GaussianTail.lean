module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring

/-! The Gaussian tilt used in the critical and supercritical energy estimate. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MatrixChaos.Energy

/-- Weighting the log-energy Gaussian by its exponential shifts its mean from
minus half the variance to plus half the variance. -/
private theorem gaussianReal_energy_tilt {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal (-(v : ℝ) / 2) v).withDensity (fun z => ENNReal.ofReal (Real.exp z)) =
      gaussianReal ((v : ℝ) / 2) v := by
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul volume (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext z
  rw [Pi.mul_apply, gaussianPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def]
  rw [mul_assoc, ← Real.exp_add, mul_eq_mul_left_iff, Real.exp_eq_exp]
  left
  have hvR : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  field_simp
  ring

/-- The exponentially weighted upper tail beyond one standard deviation above the shifted mean
has the fixed, strictly positive standard Gaussian mass of `(1, ∞)`. -/
theorem gaussianReal_energy_tail {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (ha : a ≤ (v : ℝ) / 2 + Real.sqrt v) :
    0 < gaussianReal 0 1 (Ioi 1) ∧
      gaussianReal 0 1 (Ioi 1) ≤
        ∫⁻ z in Ioi a, ENNReal.ofReal (Real.exp z) ∂gaussianReal (-(v : ℝ) / 2) v := by
  have hvR : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let c := Real.sqrt (v : ℝ)
  have hc : 0 < c := Real.sqrt_pos.2 hvR
  have hc₂ : NNReal.mk (c ^ 2) (sq_nonneg c) = v :=
    NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have hmap : ((gaussianReal 0 1).map (fun z => c * z)).map
      (fun z => z + (v : ℝ) / 2) = gaussianReal ((v : ℝ) / 2) v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    rw [hc₂, gaussianReal_map_add_const,
      zero_add]
  have hpre : (fun z : ℝ => c * z + (v : ℝ) / 2) ⁻¹' Ioi ((v : ℝ) / 2 + c) = Ioi 1 := by
    ext z
    change (v : ℝ) / 2 + c < c * z + (v : ℝ) / 2 ↔ 1 < z
    constructor
    · intro hz
      by_contra! hz'
      have h := mul_le_mul_of_nonneg_left hz' hc.le
      linarith
    · intro hz
      have h := mul_lt_mul_of_pos_left hz hc
      linarith
  constructor
  · rw [pos_iff_ne_zero]
    intro h
    have hz := gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero h
    simp [Real.volume_Ioi] at hz
  · rw [← withDensity_apply _ measurableSet_Ioi, gaussianReal_energy_tilt hv]
    refine le_trans ?_ (measure_mono (Ioi_subset_Ioi ha))
    rw [← hmap, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_apply (by fun_prop) measurableSet_Ioi]
    change _ ≤ gaussianReal 0 1 ((fun z : ℝ => c * z + (v : ℝ) / 2) ⁻¹' _)
    rw [hpre]

/-- Truncating below one standard deviation above the shifted mean leaves a fixed deficit
in the tilted mass. -/
theorem gaussianReal_energy_trunc {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (ha : a ≤ (v : ℝ) / 2 + Real.sqrt v) :
    (∫⁻ z, (Iic a).indicator (fun z => ENNReal.ofReal (Real.exp z)) z
      ∂gaussianReal (-(v : ℝ) / 2) v) ≤ 1 - gaussianReal 0 1 (Ioi 1) := by
  let μ := gaussianReal (-(v : ℝ) / 2) v
  let f := fun z => ENNReal.ofReal (Real.exp z)
  have ht : (∫⁻ z, f z ∂μ) = 1 := by
    rw [← Measure.restrict_univ (μ := μ), ← withDensity_apply _ MeasurableSet.univ]
    exact congrArg (fun m : Measure ℝ => m univ) (gaussianReal_energy_tilt hv) |>.trans measure_univ
  rw [lintegral_indicator measurableSet_Iic]
  have hsum : (∫⁻ z in Iic a, f z ∂μ) + (∫⁻ z in Ioi a, f z ∂μ) = 1 := by
    rw [← compl_Iic, lintegral_add_compl _ measurableSet_Iic, ht]
  have hle := (gaussianReal_energy_tail hv ha).2
  exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one))
    ((add_le_add_left hle _).trans_eq ((add_comm _ _).trans hsum))

end MatrixChaos.Energy
