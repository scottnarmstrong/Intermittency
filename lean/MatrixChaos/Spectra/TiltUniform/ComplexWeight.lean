module

public import MatrixChaos.Spectra.Flow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MatrixChaos.Spectra.Tilt.Weight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Complex finite-depth tilt weights and their strict moment margin (`12-spectra.tex:157`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal

namespace MatrixChaos.Spectra

/-- The holomorphic extension uses a bilinear square in the Gaussian normalization. -/
@[expose] noncomputable def complexTiltWeight {d : ℕ} (k t : ℝ)
    (L : Fin d → ℝ) (ζ : Fin d → ℂ) : ℂ :=
  Complex.exp ((∑ i, ζ i * (L i : ℂ)) - (k : ℂ) / 2 * (∑ i, ζ i ^ 2) * (t : ℂ))

theorem differentiable_complexTiltWeight {d : ℕ} (k t : ℝ) (L : Fin d → ℝ) :
    Differentiable ℂ (complexTiltWeight k t L) := by
  unfold complexTiltWeight
  fun_prop

theorem norm_complexTiltWeight {d : ℕ} (k t : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℂ) :
    ‖complexTiltWeight k t L ζ‖ =
      Real.exp ((∑ i, (ζ i).re * L i) - k * (∑ i, (ζ i).re ^ 2) / 2 * t) *
        Real.exp (k * (∑ i, (ζ i).im ^ 2) / 2 * t) := by
  rw [complexTiltWeight, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, pow_two, mul_zero, sub_zero,
    Finset.sum_sub_distrib]
  ring

/-- The real Brownian exponential moment gives the modulus moment on the complex tube. -/
theorem integral_norm_rpow_complexTiltWeight {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hd : 2 ≤ d} {v : ℝ} (hv : 0 < v)
    {Y : ℝ≥0 → Ω → Fin d → ℝ}
    (hY : IsDriftedBrownian Y (qrDrift d hd v)
      (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    (ζ : Fin d → ℂ) (hζ : (fun i => (ζ i).re) ∈ sumZero d) (t : ℝ≥0) (s : ℝ) :
    let k := spectraK d hd v
    let I := qrRate d hd v hv (tiltPoint d hd v (fun i => (ζ i).re) hζ)
    let w := fun ω => complexTiltWeight k t (Y t ω - (t : ℝ) • qrDrift d hd v) ζ
    Integrable (fun ω => ‖w ω‖ ^ s) P ∧
      (∫ ω, ‖w ω‖ ^ s ∂P) =
        Real.exp (((s ^ 2 - s) * I + s * k * (∑ i, (ζ i).im ^ 2) / 2) * t) := by
  intro k I w
  let θ : Fin d → ℝ := fun i => (ζ i).re
  let u := fun ω => Real.exp (θ ⬝ᵥ (Y t ω - (t : ℝ) • qrDrift d hd v) - I * t) ^ s
  let b := k * (∑ i, (ζ i).im ^ 2) / 2
  have hU : Integrable u P ∧ (∫ ω, u ω ∂P) = Real.exp ((s ^ 2 - s) * I * t) :=
    integral_rpow_tilt_exponential hv (hθ := hζ) hY t s
  have he (ω : Ω) : ‖w ω‖ ^ s = u ω * Real.exp (b * t * s) := by
    rw [show ‖w ω‖ = _ from norm_complexTiltWeight k t _ ζ,
      Real.mul_rpow (Real.exp_nonneg _) (Real.exp_nonneg _)]
    have hI : I = k * (∑ i, (ζ i).re ^ 2) / 2 := by
      rw [show I = _ from tiltRate_eq hv hd θ hζ]
      simp only [dotProduct, θ, pow_two, k]
    simp only [u, dotProduct, θ, hI, b, ← Real.exp_mul]
  simp_rw [he]
  refine ⟨hU.1.mul_const _, ?_⟩
  rw [integral_mul_const, hU.2, ← Real.exp_add]
  congr 1
  dsimp only [b]
  ring

/-- A compact sublevel with strictly negative real increment exponent has a complex neighborhood
with a uniform negative exponent. The neighborhood is relative to the complex zero-sum subspace
when used for the tilt law. -/
theorem exists_complexTilt_moment_margin {d : ℕ} {k s : ℝ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K)
    (hsub : ∀ θ ∈ K, (s ^ 2 - s) * (k * (∑ i, θ i ^ 2) / 2) < (s - 1) * d) :
    ∃ c > (0 : ℝ), ∃ U : Set (Fin d → ℂ), IsOpen U ∧
      (∀ θ ∈ K, (fun i => (θ i : ℂ)) ∈ U) ∧
      ∀ ζ ∈ U, (s ^ 2 - s) * (k * (∑ i, (ζ i).re ^ 2) / 2) +
        s * k * (∑ i, (ζ i).im ^ 2) / 2 ≤ (s - 1) * d - c := by
  let a (θ : Fin d → ℝ) := (s ^ 2 - s) * (k * (∑ i, θ i ^ 2) / 2)
  let A (ζ : Fin d → ℂ) := a (fun i => (ζ i).re) + s * k * (∑ i, (ζ i).im ^ 2) / 2
  have hA : Continuous A := by dsimp only [A, a]; fun_prop
  have ha : Continuous a := by dsimp only [a]; fun_prop
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, zero_lt_one, ∅, isOpen_empty, by simp [h], by simp⟩
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn h ha.continuousOn
  let c := ((s - 1) * d - a x) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr (hsub x hx))
  refine ⟨c, hc, A ⁻¹' Iio ((s - 1) * d - c), isOpen_Iio.preimage hA, ?_, ?_⟩
  · intro θ hθ
    have hθx := hmax hθ
    change a θ ≤ a x at hθx
    change A (fun i => (θ i : ℂ)) < (s - 1) * d - c
    have hreal : A (fun i => (θ i : ℂ)) = a θ := by simp [A]
    rw [hreal]
    linarith only [hθx, hc, show 2 * c = (s - 1) * d - a x by dsimp only [c]; ring]
  · exact fun _ hζ => (show A _ < _ from hζ).le

end MatrixChaos.Spectra
