module

import IntermittentField.Signed.Curl.Curl
public import IntermittentField.Frozen.Defs.signedGradientPairing
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Proof of `IntermittentField.signedGradient_curl_free`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem signedGradient_curl_free [NeZero d] (ω : ℤ → ShellField d) (k i j : Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) :
    signedGradientPairing ω (fun x ↦ Matrix.single i k (fderiv ℝ φ x (EuclideanSpace.single j 1))) =
      signedGradientPairing ω (fun x ↦ Matrix.single j k (fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hint0 : ∀ a : Fin d, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0,
      fderiv ℝ φ x (EuclideanSpace.single a 1) = 0 := fun a ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have h1 : Continuous (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single a 1)) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have h1i : Integrable (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single a 1)) :=
        h1.integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ _)
      have h2 : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (g := φ)
        (v := EuclideanSpace.single a 1) (by simp) (by simpa using h1i)
        (by simpa using h2) (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ hd _)
      simpa using this
    · intro x hx
      have : x ∉ tsupport φ := fun h ↦ hx (hφD h)
      rw [fderiv_of_notMem_tsupport ℝ this]; rfl
  have hsymm : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) :=
    fun x ↦ by
      have hdd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        ((hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
      rw [fderiv_clm_apply hdd (differentiableAt_const _), fderiv_clm_apply hdd (differentiableAt_const _)]
      have := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
      simpa using this (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [sgcurl_pairing_single, sgcurl_pairing_single]
  simp only [hsymm, hint0, ite_self, add_zero]

end

end IntermittentField.Provider
