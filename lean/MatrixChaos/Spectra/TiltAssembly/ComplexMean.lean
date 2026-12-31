module

public import MatrixChaos.Spectra.TiltUniform.ComplexWeight
import MatrixChaos.Spectra.Tilt.Weight
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Tilted

/-! The complex tilt weight of a drifted Brownian motion has mean one (`12-spectra.tex:157`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The complex tilt weight is a martingale normalization: its mean is one for every complex
parameter in the zero-sum space. The real Gaussian moment generating function of the imaginary
direction, under the measure tilted in the real direction, is continued analytically. -/
theorem integral_complexTiltWeight {hd : 2 ≤ d} {v : ℝ} (hv : 0 < v) {Y : ℝ≥0 → Ω → Fin d → ℝ}
    (hY : IsDriftedBrownian Y (qrDrift d hd v)
      (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    {ζ : Fin d → ℂ} (hre : (fun i => (ζ i).re) ∈ sumZero d) (him : (fun i => (ζ i).im) ∈ sumZero d)
    (t : ℝ≥0) :
    (∫ ω, complexTiltWeight (spectraK d hd v) t (Y t ω - (t : ℝ) • qrDrift d hd v) ζ ∂P) = 1 := by
  let k := spectraK d hd v
  let θ : Fin d → ℝ := fun i => (ζ i).re
  let η : Fin d → ℝ := fun i => (ζ i).im
  let Z (ω : Ω) := Y t ω - (t : ℝ) • qrDrift d hd v
  let f (ω : Ω) := θ ⬝ᵥ Z ω - k * (θ ⬝ᵥ θ) / 2 * t
  let W (ω : Ω) := η ⬝ᵥ Z ω
  let m : ℝ := k * t * (θ ⬝ᵥ η)
  let V : ℝ := k * t * (η ⬝ᵥ η)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 ≤ k := div_nonneg (by positivity) (by linarith)
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hk t.2)
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (η i))
  have hreal {α : Fin d → ℝ} (hα : α ∈ sumZero d) :
      Integrable (fun ω => Real.exp (α ⬝ᵥ Z ω - k * (α ⬝ᵥ α) / 2 * t)) P ∧
        (∫ ω, Real.exp (α ⬝ᵥ Z ω - k * (α ⬝ᵥ α) / 2 * t) ∂P) = 1 := by
    have h := integral_rpow_tilt_exponential hv (hθ := hα) hY t 1
    simpa [tiltRate_eq hv hd α hα, Real.rpow_one, k, Z] using h
  have hf := hreal hre
  have : IsProbabilityMeasure (P.tilted f) := isProbabilityMeasure_tilted hf.1
  have hF (ω : Ω) : Real.exp (f ω) / (∫ ω, Real.exp (f ω) ∂P) = Real.exp (f ω) := by
    rw [show (∫ ω, Real.exp (f ω) ∂P) = 1 from hf.2, div_one]
  have hmgf : mgf W (P.tilted f) = mgf id (gaussianReal m V.toNNReal) := by
    rw [mgf_id_gaussianReal]
    funext u
    have hα : θ + u • η ∈ sumZero d := by
      change ∑ i, (θ i + u * η i) = 0
      have h₁ : ∑ i, θ i = 0 := hre
      have h₂ : ∑ i, η i = 0 := him
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂, mul_zero, add_zero]
    have h := (hreal hα).2
    rw [mgf, integral_tilted]
    simp only [hF, smul_eq_mul]
    have he (ω : Ω) : Real.exp (f ω) * Real.exp (u * W ω) =
        Real.exp (m * u + V * u ^ 2 / 2) *
          Real.exp ((θ + u • η) ⬝ᵥ Z ω - k * ((θ + u • η) ⬝ᵥ (θ + u • η)) / 2 * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [f, W, m, V, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm η θ]
      ring
    simp_rw [he]
    rw [integral_const_mul, h, mul_one, Real.coe_toNNReal _ hV]
  have hset : integrableExpSet W (P.tilted f) = univ := by
    rw [integrableExpSet_eq_of_mgf hmgf, integrableExpSet_id_gaussianReal]
  have hc := eqOn_complexMGF_of_mgf hmgf (x := Complex.I) (by
    change _ ∈ interior _
    rw [hset, interior_univ]
    exact mem_univ _)
  rw [complexMGF_id_gaussianReal, complexMGF, integral_tilted] at hc
  simp only [hF] at hc
  have he (ω : Ω) : complexTiltWeight k t (Z ω) ζ =
      Complex.exp (-(Complex.I * m + V * Complex.I ^ 2 / 2)) *
        (Real.exp (f ω) • Complex.exp (Complex.I * W ω)) := by
    have hζ (i : Fin d) : ζ i = θ i + η i * Complex.I := (Complex.re_add_im (ζ i)).symm
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      complexTiltWeight]
    congr 1
    have h₁ : (∑ i, ζ i * (Z ω i : ℂ)) = (θ ⬝ᵥ Z ω : ℝ) + (η ⬝ᵥ Z ω : ℝ) * Complex.I := by
      simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hζ]; ring
    have h₂ : (∑ i, ζ i ^ 2) = (θ ⬝ᵥ θ : ℝ) + 2 * (θ ⬝ᵥ η : ℝ) * Complex.I - (η ⬝ᵥ η : ℝ) := by
      simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hζ]
      linear_combination (η i : ℂ) ^ 2 * Complex.I_sq
    rw [h₁, h₂]
    simp only [f, W, m, V]
    push_cast
    linear_combination ((k * t * (η ⬝ᵥ η : ℝ) / 2) : ℂ) * Complex.I_sq
  change (∫ ω, complexTiltWeight k t (Z ω) ζ ∂P) = 1
  simp_rw [he]
  rw [integral_const_mul, hc, Real.coe_toNNReal _ hV, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero]

end MatrixChaos.Spectra
