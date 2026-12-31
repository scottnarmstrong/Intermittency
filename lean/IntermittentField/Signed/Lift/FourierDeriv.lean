module

public import IntermittentField.Signed.Lift.FourierMul
import MatrixChaos.Common.Sobolev.Basic.Test
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Fourier transform of a directional derivative of a test function

`𝓕(∂_v ψ)(ξ) = 2πi ⟨ξ, v⟩ 𝓕ψ(ξ)` for a test function `ψ`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- `𝓕 (∂_v ψ) ξ = 2πi ⟨v, ξ⟩ 𝓕 ψ ξ` for a test function `ψ`. -/
theorem sglift_fourier_fderiv {d : ℕ} (ψ : TF d) (v ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((fderiv ℝ ψ x v : ℝ) : ℂ)) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℝ)) * 𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (ψ x : ℂ)) ξ := by
  have h := congrArg (fun F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) => F ξ)
    (SchwartzMap.fourier_lineDerivOp_eq (MatrixChaos.testSchwartz ψ) v)
  have hT : (fun x : EuclideanSpace ℝ (Fin d) => (inner ℝ x v : ℝ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  simp only [SchwartzMap.fourier_coe, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hT] at h
  have e : ((∂_{v} (MatrixChaos.testSchwartz ψ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) =
      fun x => ((fderiv ℝ ψ x v : ℝ) : ℂ) := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply]
    have hψ : HasFDerivAt (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (fderiv ℝ ψ x) x :=
      ((ψ.contDiff.differentiable (by simp)) x).hasFDerivAt
    have hd : HasFDerivAt (fun x => ((ψ x : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ψ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hψ
    rw [show (⇑(MatrixChaos.testSchwartz ψ) : EuclideanSpace ℝ (Fin d) → ℂ) = fun x => ((ψ x : ℝ) : ℂ) from
      MatrixChaos.testSchwartz_coe ψ, (hd.differentiableAt).lineDeriv_eq_fderiv, hd.fderiv]
    rfl
  rw [e, MatrixChaos.testSchwartz_coe] at h
  simp only [smul_eq_mul, Complex.real_smul] at h
  rw [h]; ring

end IntermittentField
