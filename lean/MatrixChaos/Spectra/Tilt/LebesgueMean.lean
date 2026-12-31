module

public import MatrixChaos.Spectra.Flow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Tilt.SpatialMoments
import Mathlib.MeasureTheory.Integral.Prod

/-! The expectation of a bounded spatial test against the finite-depth tilt. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hΞm : Measurable Ξ} {hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ}

/-- The expected test integral of the tilt is its Lebesgue integral. -/
theorem integral_spatial_tiltWeight_eq (hE' : IsSmoothContVersion hX β E')
    (hL : ∀ x : EuclideanSpace ℝ (Fin d),
      let v := energyExponent d σS2 β
      IsDriftedBrownian
        (fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x))
        (qrDrift d hd v) (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    (t : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) {b : ℝ} (hfb : ∀ x, |f x| ≤ b)
    (hfs : Bornology.IsBounded (Function.support f)) :
    let w := fun ω x => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
    Integrable (fun ω => ∫ x, f x * w ω x) P ∧
      (∫ ω, (∫ x, f x * w ω x) ∂P) = ∫ x, f x := by
  intro w
  let A := Function.support f
  let : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfs.measure_lt_top (μ := volume)⟩
  have H := memLp_weighted_tiltWeight (hθ := hθ) (hv0 := hv0) (hΞm := hΞm) (hΞ := hΞ)
    hE' hL t zero_lt_one (μ := volume.restrict A) hfm hfb
  have hi : Integrable (fun p : Ω × EuclideanSpace ℝ (Fin d) => f p.2 * w p.1 p.2)
      (P.prod (volume.restrict A)) := H.integrable (by simp)
  have he (ω : Ω) : ∫ x in A, f x * w ω x = ∫ x, f x * w ω x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      by rw [Function.notMem_support.1 hx, zero_mul]
  refine ⟨hi.integral_prod_left.congr (.of_forall he), ?_⟩
  simp_rw [← he]
  rw [integral_integral_swap hi, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := f) (s := A) (fun _ hx => Function.notMem_support.1 hx)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change (∫ ω, f x * w ω x ∂P) = f x
  rw [integral_const_mul]
  have hw := (integral_rpow_tilt_exponential hv0 (hθ := hθ) (hL x) t 1).2
  have hw' : ∫ ω, w ω x ∂P = 1 := by simpa [w, tiltWeight] using hw
  rw [hw', mul_one]

end MatrixChaos.Spectra
