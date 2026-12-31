module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import MatrixChaos.Common.Sobolev.Basic.Test
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Fourier transform of a product of two test functions

`𝓕(φψ)(ξ) = ∫ 𝓕φ(ξ - η) 𝓕ψ(η) dη` for test functions `φ, ψ` (by Fourier inversion for `ψ` and
Fubini); the Fourier transform of a test function is integrable (it is a Schwartz function).
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- The Fourier transform of a test function is integrable. -/
theorem sglift_integrable_fourier (φ : TF d) : Integrable (𝓕 (fun x : E => (φ x : ℂ))) := by
  have := (𝓕 (MatrixChaos.testSchwartz φ)).integrable (μ := volume)
  rwa [SchwartzMap.fourier_coe, MatrixChaos.testSchwartz_coe] at this

/-- A test function is integrable (as a complex-valued function). -/
theorem sglift_integrable (φ : TF d) : Integrable (fun x : E => (φ x : ℂ)) :=
  (MatrixChaos.testSchwartz φ).integrable

/-- The Fourier transform of a product of test functions is the convolution of the transforms. -/
theorem sglift_fourier_mul (φ ψ : TF d) (ξ : E) :
    𝓕 (fun x : E => ((φ x * ψ x : ℝ) : ℂ)) ξ =
      ∫ η, 𝓕 (fun x : E => (φ x : ℂ)) (ξ - η) * 𝓕 (fun x : E => (ψ x : ℂ)) η := by
  set g : E → ℂ := fun x => (ψ x : ℂ) with hg
  set f : E → ℂ := fun x => (φ x : ℂ) with hf
  have hgc : Continuous g := Complex.continuous_ofReal.comp ψ.continuous
  have hinv : ∀ x, g x = ∫ η, 𝐞 (inner ℝ η x) • 𝓕 g η := fun x => by
    rw [← Real.fourierInv_eq, hgc.fourierInv_fourier_eq (sglift_integrable ψ)
      (sglift_integrable_fourier ψ)]
  have e1 : 𝓕 (fun x : E => ((φ x * ψ x : ℝ) : ℂ)) ξ =
      ∫ x, ∫ η, 𝐞 (-inner ℝ x ξ) • (f x * (𝐞 (inner ℝ η x) • 𝓕 g η)) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.ofReal_mul]
    rw [show ((ψ x : ℝ) : ℂ) = g x from rfl, hinv x]
    simp only [Circle.smul_def, smul_eq_mul, integral_const_mul]
    rw [hf]
  have hF : Integrable (Function.uncurry fun x η : E => 𝐞 (-inner ℝ x ξ) • (f x * (𝐞 (inner ℝ η x) • 𝓕 g η)))
      (volume.prod volume) := by
    have hfc : Continuous f := Complex.continuous_ofReal.comp φ.continuous
    have hGc : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
        (sglift_integrable ψ)
    refine ((sglift_integrable φ).norm.mul_prod (sglift_integrable_fourier ψ).norm).mono' ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have h1 : Continuous fun z : E × E => (𝐞 (-inner ℝ z.1 ξ) : ℂ) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop)))
      have h2 : Continuous fun z : E × E => (𝐞 (inner ℝ z.2 z.1) : ℂ) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop)))
      simp only [Circle.smul_def, smul_eq_mul]
      exact h1.mul ((hfc.comp continuous_fst).mul (h2.mul (hGc.comp continuous_snd)))
    · simp [Function.uncurry, Circle.smul_def, hf, hg]
  have key : ∀ η : E, ∫ x, 𝐞 (-inner ℝ x ξ) • (f x * (𝐞 (inner ℝ η x) • 𝓕 g η)) =
      𝓕 f (ξ - η) * 𝓕 g η := fun η => by
    rw [Real.fourier_eq f (ξ - η), ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hc : ((𝐞 (-inner ℝ x (ξ - η)) : Circle) : ℂ) =
        (𝐞 (-inner ℝ x ξ) : Circle) * (𝐞 (inner ℝ η x) : Circle) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      congr 2
      rw [inner_sub_right, real_inner_comm η x]; ring
    simp only [Circle.smul_def, smul_eq_mul, hc]
    ring
  rw [e1, integral_integral_swap hF]
  exact integral_congr_ae (Filter.Eventually.of_forall key)

end IntermittentField
