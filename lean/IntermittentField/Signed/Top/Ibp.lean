module

public import IntermittentField.Signed.Lift.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import IntermittentField.Frozen.Defs.signedGradientPairing

/-!
# Integration by parts against the linear function `ℓ_ξ`

`sections/07-inviscid.tex:246-247`: for a test function `φ` and `ξ ∈ ℝ^d`, `∫ ℓ_ξ ∂_iφ = −ξ_i ∫ φ`,
with `ℓ_ξ(x) = ξ · x`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ}

/-- `∫ ℓ_ξ ∂_iφ = −ξ_i ∫ φ` for a test function `φ`. -/
theorem sgtop_integral_vecDot_fderiv (ξ : Vec d) (φ : TF d) (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), vecDot ξ (WithLp.ofLp x) * fderiv ℝ (fun y ↦ φ y) x
        (EuclideanSpace.single i 1) = -(ξ i * ∫ x, φ x) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ k, ξ k • (EuclideanSpace.proj k : _ →L[ℝ] ℝ)
  have hL : (fun x : EuclideanSpace ℝ (Fin d) ↦ vecDot ξ (WithLp.ofLp x)) = ⇑L := by
    funext x; simp [L, vecDot]
  have hd : ∀ x, fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ vecDot ξ (WithLp.ofLp x)) x = L := fun x ↦ by
    rw [hL]; exact L.fderiv
  have hφd : Differentiable ℝ (fun y ↦ φ y) := φ.contDiff.differentiable (by simp)
  have hφi : Integrable (fun y ↦ φ y) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hφ' : Continuous fun x ↦ fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x ↦ fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1) :=
    φ.hasCompactSupport.fderiv_apply ℝ _
  have hLc : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ vecDot ξ (WithLp.ofLp x) := by rw [hL]; exact L.continuous
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x : EuclideanSpace ℝ (Fin d) ↦ vecDot ξ (WithLp.ofLp x)) (g := fun y ↦ φ y)
    (v := EuclideanSpace.single i 1)
    (by simp only [hd]; exact hφi.const_mul _)
    (hLc.mul hφ' |>.integrable_of_hasCompactSupport hcs.mul_left)
    (hLc.mul φ.continuous |>.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
    (fun x _ ↦ by rw [hL]; exact L.differentiableAt) (fun x _ ↦ hφd x)
  rw [this]
  simp only [hd, L]
  simp [integral_const_mul]

end IntermittentField
