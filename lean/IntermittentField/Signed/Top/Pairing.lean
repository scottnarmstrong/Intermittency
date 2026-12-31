module

public import IntermittentField.Signed.Top.Ibp
public import IntermittentField.Frozen.Defs.signedGradientPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import IntermittentField.Signed.Rep.Linear

/-!
# The pairing of `𝟙_D J⁰₀ ξ` with a gradient test

`sections/07-inviscid.tex:246-247`. For `Φ = e_i e_jᵀ φ` with `φ ∈ C_c^∞(D)`, the pairing of the matrix field
`𝟙_D J⁰₀ ξ ξᵀ` with `(Φξ)ξᵀ = φ ξ_j e_i ξᵀ` equals `−ξ_j ∫ u_ξ ∂_iφ`, by linearity of `ξ ↦ u⁰₀[ξ]`, `w_ξ = u_ξ − ℓ_ξ`
and `∫ ℓ_ξ ∂_iφ = −ξ_i ∫ φ`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ}

private theorem sgtop_entry (ξ : Vec d) (i j : Fin d) (φ : TF d) (x : EuclideanSpace ℝ (Fin d)) (a k : Fin d) :
    Matrix.vecMulVec (MatrixChaos.testMatrix (Pi.single i (Pi.single j φ) : Fin d → Fin d → TF d) x *ᵥ ξ) ξ a k =
      if a = i then ξ j * ξ k * φ x else 0 := by
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, MatrixChaos.testMatrix, Matrix.of_apply]
  by_cases h : a = i
  · subst h
    have e : ∀ l, (Pi.single j φ : Fin d → TF d) l x = if l = j then φ x else 0 := fun l ↦ by
      by_cases hl : l = j
      · subst hl; simp
      · simp [hl]
    simp [e]
    ring
  · simp [h]

variable [NeZero d] in
/-- **The pairing with `e_i e_jᵀ φ`, `φ ∈ C_c^∞(D)`**: `−ξ_j ∫ u⁰₀[ξ] ∂_iφ`. -/
theorem sgtop_pairing (ω : ℤ → ShellField d) (ξ : Vec d)
    (hlin : inviscidSolution 0 ξ ω = ∑ k, ξ k • inviscidSolution 0 (Pi.single k 1) ω)
    (i j : Fin d) (φ : TF d) (hφ : tsupport φ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) :
    signedGradientPairing ω (fun x ↦ Matrix.vecMulVec
        (MatrixChaos.testMatrix (Pi.single i (Pi.single j φ) : Fin d → Fin d → TF d) x *ᵥ ξ) ξ) =
      -(ξ j * ∫ x : EuclideanSpace ℝ (Fin d), inviscidSolution 0 ξ ω (WithLp.ofLp x) *
        fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1)) := by
  set w : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦
    inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) - vecDot (Pi.single k 1) (WithLp.ofLp x) with hw
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1) with hg
  have hgc : Continuous g := (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgk : HasCompactSupport g := φ.hasCompactSupport.fderiv_apply ℝ _
  have hwi : ∀ k, Integrable fun x ↦ w k x * g x := fun k ↦
    ((sgrep_hasCompactSupport (d := d) (Pi.single k 1) ω).1.mul hgc).integrable_of_hasCompactSupport
      (sgrep_hasCompactSupport (d := d) (Pi.single k 1) ω).2.mul_right
  have hspan : ∀ x, ∑ k, ξ k * w k x = inviscidSolution 0 ξ ω (WithLp.ofLp x) - vecDot ξ (WithLp.ofLp x) := by
    intro x
    have h1 : inviscidSolution 0 ξ ω (WithLp.ofLp x) =
        ∑ k, ξ k * inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) := by
      rw [hlin]; simp
    have h2 : vecDot ξ (WithLp.ofLp x) = ∑ k, ξ k * vecDot (Pi.single k 1) (WithLp.ofLp x) := by
      simp [vecDot, Pi.single_apply]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [hw]; ring
  have hfd : ∀ (a k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (fun y ↦ Matrix.vecMulVec (MatrixChaos.testMatrix
        (Pi.single i (Pi.single j φ) : Fin d → Fin d → TF d) y *ᵥ ξ) ξ a k) x (EuclideanSpace.single a 1) =
      if a = i then ξ j * ξ k * g x else 0 := by
    intro a k x
    simp only [sgtop_entry]
    by_cases h : a = i
    · subst h
      simp only [ite_true, hg]
      rw [fderiv_const_mul (φ.contDiff.differentiable (by simp) x)]
      simp
    · simp [h]
  unfold signedGradientPairing
  simp only [hfd]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (by simp)]
  simp only [↓reduceIte]
  have h1 : ∑ k, -∫ x, w k x * (ξ j * ξ k * g x) =
      -(ξ j * ∫ x, (inviscidSolution 0 ξ ω (WithLp.ofLp x) - vecDot ξ (WithLp.ofLp x)) * g x) := by
    have e : ∀ k, ∫ x, w k x * (ξ j * ξ k * g x) = ξ j * (ξ k * ∫ x, w k x * g x) := fun k ↦ by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    have e2 : ∫ x, (inviscidSolution 0 ξ ω (WithLp.ofLp x) - vecDot ξ (WithLp.ofLp x)) * g x =
        ∑ k, ξ k * ∫ x, w k x * g x := by
      simp_rw [← hspan, Finset.sum_mul]
      rw [integral_finsetSum _ fun k _ ↦ ?_]
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [← integral_const_mul]; simp only [mul_assoc]
      · simpa only [mul_assoc] using (hwi k).const_mul (ξ k)
    simp only [e, e2, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h2 : ∑ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, Matrix.vecMulVec
      (MatrixChaos.testMatrix (Pi.single i (Pi.single j φ) : Fin d → Fin d → TF d) x *ᵥ ξ) ξ k k =
      ξ j * ξ i * ∫ x, φ x := by
    simp only [sgtop_entry]
    rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp only [↓reduceIte]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_const_mul]
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ h))]
  have h3 := sgtop_integral_vecDot_fderiv ξ φ i
  rw [h1, h2]
  have h4 : ∫ x, (inviscidSolution 0 ξ ω (WithLp.ofLp x) - vecDot ξ (WithLp.ofLp x)) * g x =
      (∫ x, inviscidSolution 0 ξ ω (WithLp.ofLp x) * g x) - ∫ x, vecDot ξ (WithLp.ofLp x) * g x := by
    have hec : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.ofLp x :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous
    have hu : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ inviscidSolution 0 ξ ω (WithLp.ofLp x) :=
      (sgrep_inviscidSolution_spec 0 ξ ω).1.comp hec
    have hl : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ vecDot ξ (WithLp.ofLp x) := by
      unfold vecDot; fun_prop
    simp only [sub_mul]
    exact integral_sub ((hu.mul hgc).integrable_of_hasCompactSupport hgk.mul_left)
      ((hl.mul hgc).integrable_of_hasCompactSupport hgk.mul_left)
  rw [h4]
  simp only [hg] at h3 ⊢
  rw [h3]
  ring

end IntermittentField
