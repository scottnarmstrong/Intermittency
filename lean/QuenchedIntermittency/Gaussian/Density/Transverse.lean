module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QuenchedIntermittency.Gaussian.Density.FourierDensity

/-!
# Transverse rotational spans in complex Euclidean space
-/

public section

open MeasureTheory Set

namespace QuenchedIntermittency.Gaussian

variable {ι : Type*}

local notation "E" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℂ ι

private noncomputable def euclideanMapCLM {K L : Type*} [RCLike K] [RCLike L]
    (T : K →L[ℝ] L) : EuclideanSpace K ι →L[ℝ] EuclideanSpace L ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ L)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ T.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ K) i))

/-- The coordinatewise inclusion of real Euclidean vectors in complex Euclidean space. -/
noncomputable def euclideanOfReal : E →L[ℝ] H := euclideanMapCLM Complex.ofRealCLM

/-- The coordinatewise real part of a complex Euclidean vector. -/
noncomputable def euclideanRe : H →L[ℝ] E := euclideanMapCLM Complex.reCLM

/-- The coordinatewise imaginary part of a complex Euclidean vector. -/
noncomputable def euclideanIm : H →L[ℝ] E := euclideanMapCLM Complex.imCLM

@[simp] theorem euclideanOfReal_apply (x : E) (i : ι) :
    euclideanOfReal x i = (x i : ℂ) := by
  simp [euclideanOfReal, euclideanMapCLM]

@[simp] theorem euclideanRe_apply (x : H) (i : ι) :
    euclideanRe x i = (x i).re := by
  simp [euclideanRe, euclideanMapCLM]

@[simp] theorem euclideanIm_apply (x : H) (i : ι) :
    euclideanIm x i = (x i).im := by
  simp [euclideanIm, euclideanMapCLM]

private theorem euclidean_complex_reconstruct (x : H) :
    euclideanOfReal (euclideanRe x) + Complex.I • euclideanOfReal (euclideanIm x) = x := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, euclideanOfReal_apply, euclideanRe_apply,
    euclideanIm_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

variable [Fintype ι]

/-- At almost every frequency the rotated values of the symbol span the transverse directions.
It suffices for the real part of the symbol to be analytic and nonzero away from the origin. -/
theorem ae_inner_eq_zero_of_transverse_orbit {a : E → H}
    (han : AnalyticOnNhd ℝ (euclideanRe ∘ a) univ) {v : E} (hv : v ≠ 0)
    (hav : euclideanRe (a v) ≠ 0)
    (haRe : ∀ ξ, euclideanRe (a ξ) ∈ (ℝ ∙ ξ)ᗮ)
    (haIm : ∀ ξ, euclideanIm (a ξ) ∈ (ℝ ∙ ξ)ᗮ) :
    ∀ᵐ ξ ∂(volume : Measure E), ∀ w b : H,
      euclideanRe b ∈ (ℝ ∙ ξ)ᗮ → euclideanIm b ∈ (ℝ ∙ ξ)ᗮ →
      (∀ R : E ≃ₗᵢ[ℝ] E, inner ℂ w
        (euclideanOfReal (R (euclideanRe (a (R.symm ξ)))) +
          Complex.I • euclideanOfReal (R (euclideanIm (a (R.symm ξ))))) = 0) →
      inner ℂ w b = 0 := by
  filter_upwards [ae_exists_same_norm_analytic_ne_zero (volume : Measure E) han hv hav]
    with ξ hξ w b hbRe hbIm hw
  obtain ⟨η, hr, hη⟩ := hξ
  let L : E →ₗ[ℝ] ℂ :=
    ((innerSL ℂ w).restrictScalars ℝ).toLinearMap.comp euclideanOfReal.toLinearMap
  have hL (R : E ≃ₗᵢ[ℝ] E) (hR : R η = ξ) :
      L (R (euclideanRe (a η))) + Complex.I * L (R (euclideanIm (a η))) = 0 := by
    have hηR : R.symm ξ = η := by rw [← hR, R.symm_apply_apply]
    have h := hw R
    rw [hηR, inner_add_right, inner_smul_right] at h
    exact h
  have hperp := eq_zero_of_annihilates_transverse_orbit hr (haRe η) (haIm η) (Or.inl hη) L hL
  rw [← euclidean_complex_reconstruct b, inner_add_right, inner_smul_right]
  change L (euclideanRe b) + Complex.I * L (euclideanIm b) = 0
  rw [hperp _ hbRe, hperp _ hbIm, mul_zero, add_zero]

end QuenchedIntermittency.Gaussian

end
