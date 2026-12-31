module

public import IntermittentField.Signed.Lift.Mollify
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Pairing with a mollified function

For `f ∈ L¹` with compact support and a test function `φ`,
`∫ φ ∂_a(ρ_ε * f) = - ∫ f ∂_a(ρ_ε * φ)` (integration by parts, Fubini, evenness of `ρ_ε`).
-/

public section

namespace IntermittentField

open MeasureTheory Convolution

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ} {ε : ℝ} (hε : 0 < ε)

include hε in
/-- The derivative of a mollified test function is the mollified derivative. -/
theorem sglift_fderiv_moll (φ : TF d) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (sglift_moll ε hε φ) y v = ∫ t, sglift_rho d ε hε t * fderiv ℝ φ (y - t) v := by
  have := sglift_negInv d
  have hf : LocallyIntegrable (sglift_rho d ε hε) volume :=
    (sglift_rho_contDiff d ε hε).continuous.locallyIntegrable
  have hd := φ.hasCompactSupport.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (φ.contDiff.of_le (by exact_mod_cast le_top)) y
  have h2 := convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf (φ.hasCompactSupport.fderiv ℝ)
    ((φ.contDiff.continuous_fderiv (by simp))) y v
  rw [show sglift_moll ε hε φ = sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] φ from rfl,
    hd.fderiv, h2]
  rfl

include hε in
/-- `∫ (ρ * f) ψ = ∫ f (ρ * ψ)` for the even mollifier `ρ`. -/
theorem sglift_integral_conv_mul {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, (sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x * ψ x =
      ∫ y, f y * (sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] ψ) y := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  have hF : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      f p.2 * sglift_rho d ε hε (p.1 - p.2) * ψ p.1) (volume.prod volume) :=
    (hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (sglift_rho_integrable d ε hε)).mul_bdd
      (hψ.comp continuous_fst).aestronglyMeasurable (Filter.Eventually.of_forall fun p => hC _)
  have e1 : ∀ x, (sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x * ψ x =
      ∫ s, f s * sglift_rho d ε hε (x - s) * ψ x := fun x => by
    rw [convolution_eq_swap, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [ContinuousLinearMap.mul_apply']; ring
  have e2 : ∀ s, ∫ x, f s * sglift_rho d ε hε (x - s) * ψ x =
      f s * (sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] ψ) s := fun s => by
    rw [convolution_eq_swap, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have : sglift_rho d ε hε (s - x) = sglift_rho d ε hε (x - s) := by
      rw [← neg_sub, sglift_rho_neg]
    simp only [ContinuousLinearMap.mul_apply', this]; ring
  simp only [e1]
  rw [integral_integral_swap hF]
  exact integral_congr_ae (Filter.Eventually.of_forall e2)

include hε in
/-- `∫ φ ∂_a(ρ_ε * f) = - ∫ f ∂_a(ρ_ε * φ)` for `f ∈ L¹` with compact support. -/
theorem sglift_pair_moll {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) (hfc : HasCompactSupport f)
    (φ : TF d) (a : Fin d) :
    ∫ x, φ x * fderiv ℝ (sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x (EuclideanSpace.single a 1) =
      -∫ y, f y * fderiv ℝ (sglift_moll ε hε φ) y (EuclideanSpace.single a 1) := by
  have := sglift_negInv d
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single a 1
  have hg : ContDiff ℝ (⊤ : ℕ∞) (sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] f) :=
    HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (sglift_rho_compact d ε hε) (sglift_rho_contDiff d ε hε) hf.locallyIntegrable
  have hgc : HasCompactSupport (sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] f) :=
    HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) (sglift_rho_compact d ε hε) hfc
  have hdφ : Continuous fun x => fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg : Continuous fun x => fderiv ℝ (sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x v :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v)
    (hdφ.mul hg.continuous |>.integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv_apply ℝ v).mul_right))
    (φ.continuous.mul hdg |>.integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_right))
    (φ.continuous.mul hg.continuous |>.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right)
    (fun x _ => (φ.contDiff.differentiable (by simp)) x)
    (fun x _ => (hg.differentiable (by simp)) x)]
  congr 1
  simp only [mul_comm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) _ v)]
  rw [sglift_integral_conv_mul hε hf hdφ (φ.hasCompactSupport.fderiv_apply ℝ v)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [sglift_fderiv_moll hε, convolution_def, ContinuousLinearMap.mul_apply']

end IntermittentField
