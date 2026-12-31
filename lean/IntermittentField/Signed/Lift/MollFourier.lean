module

public import IntermittentField.Signed.Lift.Mollify
import Mathlib.Analysis.Fourier.Convolution

/-!
# Fourier transform of the mollifier

`𝓕(ρ_ε * φ) = 𝓕ρ_ε 𝓕φ`. The bounds on `𝓕ρ_ε` are those of `Signed/Mollify/Symbol`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform Convolution

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ} {ε : ℝ} (hε : 0 < ε)


include hε in
/-- `𝓕(ρ_ε * f) = 𝓕ρ_ε 𝓕f` for an integrable `f`. -/
theorem sglift_fourier_conv {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x => ((sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x : ℂ)) ξ =
      𝓕 (fun x => (sglift_rho d ε hε x : ℂ)) ξ * 𝓕 (fun x => (f x : ℂ)) ξ := by
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d ε hε x : ℂ)) :=
    (sglift_rho_integrable d ε hε).ofReal
  have e : (fun x => ((sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x : ℂ)) =
      (fun x : EuclideanSpace ℝ (Fin d) => (sglift_rho d ε hε x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x => (f x : ℂ)) := by
    funext x
    rw [convolution_def, convolution_def, ← integral_complex_ofReal]
    simp
  rw [e]
  exact Real.fourier_mul_convolution_eq h1 hf.ofReal ξ

include hε in
/-- `𝓕 (ρ_ε * φ) = 𝓕 ρ_ε · 𝓕 φ`. -/
theorem sglift_fourier_moll (φ : TF d) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x => (sglift_moll ε hε φ x : ℂ)) ξ =
      𝓕 (fun x => (sglift_rho d ε hε x : ℂ)) ξ * 𝓕 (fun x => (φ x : ℂ)) ξ :=
  sglift_fourier_conv hε (sglift_integrable φ).re ξ

end IntermittentField
