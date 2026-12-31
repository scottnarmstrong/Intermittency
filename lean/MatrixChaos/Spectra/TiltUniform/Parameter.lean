module

public import MatrixChaos.Spectra.TiltUniform.ComplexWeight
import MatrixChaos.Spectra.Tilt.Weight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Working in the ambient polydisc by complexifying the zero-sum projection (`12-spectra.tex:157`). -/

public section

open Set Matrix

namespace MatrixChaos.Spectra

/-- The complex-linear extension of the paper's orthogonal projection `projSumZero`.
It extends the parameter dependence to full polydiscs in the ambient coordinate space. -/
@[expose] noncomputable def complexTiltParameter {d : ℕ} (ζ : Fin d → ℂ) : Fin d → ℂ :=
  fun i => ζ i - (∑ j, ζ j) / (d : ℂ)

theorem differentiable_complexTiltParameter (d : ℕ) :
    Differentiable ℂ (complexTiltParameter (d := d)) := by
  unfold complexTiltParameter
  fun_prop

theorem complexTiltParameter_ofReal {d : ℕ} {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d) :
    complexTiltParameter (fun i => (θ i : ℂ)) = fun i => (θ i : ℂ) := by
  funext i
  have h : ∑ i, θ i = 0 := hθ
  simp only [complexTiltParameter, ← Complex.ofReal_sum, h, Complex.ofReal_zero,
    zero_div, sub_zero]

theorem re_complexTiltParameter_mem_sumZero {d : ℕ} [NeZero d] (ζ : Fin d → ℂ) :
    (fun i => (complexTiltParameter ζ i).re) ∈ sumZero d := by
  change (∑ i, (complexTiltParameter ζ i).re) = 0
  rw [← Complex.re_sum]
  have h : (∑ i, complexTiltParameter ζ i) = 0 := by
    simp only [complexTiltParameter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    field_simp
    ring
  rw [h, Complex.zero_re]

/-- At real parameters the extension recovers the real normalization (I_	heta). -/
theorem complexTiltWeight_ofReal {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v)
    {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d) (L : Fin d → ℝ) (t : ℝ) :
    complexTiltWeight (spectraK d hd v) t L (fun i => (θ i : ℂ)) =
      (Real.exp (θ ⬝ᵥ L - qrRate d hd v hv (tiltPoint d hd v θ hθ) * t) : ℂ) := by
  rw [complexTiltWeight, tiltRate_eq hv hd θ hθ, Complex.ofReal_exp]
  congr 1
  simp only [dotProduct, pow_two, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- A full ambient tube for the complexified tilt after projection onto the zero-sum space. -/
theorem exists_projected_complexTilt_moment_margin
    {d : ℕ} {k s : ℝ} {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hK₀ : K ⊆ sumZero d)
    (hsub : ∀ θ ∈ K, (s ^ 2 - s) * (k * (∑ i, θ i ^ 2) / 2) < (s - 1) * d) :
    ∃ c > (0 : ℝ), ∃ U : Set (Fin d → ℂ), IsOpen U ∧
      (∀ θ ∈ K, (fun i => (θ i : ℂ)) ∈ U) ∧
      ∀ ζ ∈ U, (s ^ 2 - s) * (k * (∑ i, (complexTiltParameter ζ i).re ^ 2) / 2) +
        s * k * (∑ i, (complexTiltParameter ζ i).im ^ 2) / 2 ≤ (s - 1) * d - c := by
  obtain ⟨c, hc, U, hU, hcover, hbound⟩ := exists_complexTilt_moment_margin hK hsub
  refine ⟨c, hc, complexTiltParameter ⁻¹' U,
    hU.preimage (differentiable_complexTiltParameter d).continuous, ?_, fun _ hz => hbound _ hz⟩
  intro θ hθ
  change complexTiltParameter (fun i => (θ i : ℂ)) ∈ U
  rw [complexTiltParameter_ofReal (hK₀ hθ)]
  exact hcover θ hθ

end MatrixChaos.Spectra
