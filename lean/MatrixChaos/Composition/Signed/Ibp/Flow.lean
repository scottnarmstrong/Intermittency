module

public import MatrixChaos.Composition.Signed.Ibp.Basic
import MatrixChaos.Composition.Driver.Euler
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # Integration by parts and the change of variables `x = φ(y)`

`sections/07-pf-composition.tex:8-13`: for a `C¹` diffeomorphism `φ` of `ℝ^d` with `det Dφ = 1` and
`Y = φ⁻¹`, and a `C¹` matrix field `Φ` of compact support, `∫ Φ : (DY)ᵀ = -∫ (div Φ)(φ(y)) · y dy`.
-/

public section

open MeasureTheory Matrix Function Set Filter

namespace MatrixChaos

variable {d : ℕ}

/-- `∫ Φ : (D φ⁻¹)ᵀ = -∫ (div Φ)(φ(y)) · y dy` for a `C¹` diffeomorphism `φ` with `det Dφ = 1`
(`(e.pf.comp.ibp)` of *Matrix multiplicative chaos*). -/
theorem integral_frob_jacobian_invFun {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (hbij : Bijective f) (hinv : ContDiff ℝ 1 (invFun f))
    (hdet : ∀ x, (jacobian (fun y => (f y : Fin d → ℝ)) x).det = 1)
    {Φ : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : ∀ i j, ContDiff ℝ 1 (Φ i j)) (hc : ∀ i j, HasCompactSupport (Φ i j)) :
    ∫ x, frob (Matrix.of fun i j => Φ i j x)
        (jacobian (fun y => ((invFun f y : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)) x)ᵀ =
      -∫ y, ∑ j, (jacobian (fun z i => Φ i j z) (f y)).trace * y j := by
  rw [integral_frob_jacobian_transpose (Y := fun y => (invFun f y).ofLp)
    ((PiLp.contDiff_ofLp (𝕜 := ℝ) ..).comp hinv) hΦ hc]
  congr 1
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (s := univ) MeasurableSet.univ (f := f) (f' := fun x => fderiv ℝ f x)
    (fun x _ => ((hf.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
    hbij.injective.injOn (fun x => ∑ j, (jacobian (fun z i => Φ i j z) x).trace *
      ((invFun f x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) j)
  rw [image_univ, hbij.surjective.range_eq, setIntegral_univ, setIntegral_univ] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hd : (fderiv ℝ f y : EuclideanSpace ℝ (Fin d) →L[ℝ] _).det = 1 := by
    have := hdet y
    rw [jacobian_eq_toMatrix_fderiv, LinearMap.det_toMatrix] at this
    exact this
  simp [hd, leftInverse_invFun hbij.injective y]

end MatrixChaos
