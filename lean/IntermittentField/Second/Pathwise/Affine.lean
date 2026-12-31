module

public import IntermittentField.Second.Compare.Affine
public import IntermittentField.Second.Pathwise.Equation
import AnomalousScaling.TwoLevel.B3.Equations

/-!
# The affine bound for the four sign fields (e.second.affine)

`socomp_affine` for `u = ℓ_e + z` with `z ∈ H¹₀(D)` and `∫ A(e + ∇z)·∇φ = 0`: the `H^{1/4}(D)` norm of
`z e` is at most `C ℰ(1 + ℰ)`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ}

/-- **(e.second.affine) for `z`.** For `A` uniformly elliptic on `D` with symmetric part `ν I` and error
`ℰ_{1/64}(D; A, 1) ≤ E`, and `z ∈ H¹₀(D)` with `∫ A(e + ∇z)·∇φ = 0`, `(z e)` has finite Gagliardo
seminorm of order `1/4` and `‖z e‖_{H^{1/4}(D)} ≤ C E (1 + E)`, `C = C(d)`. -/
theorem sopath_affine (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : CoeffField d), IsUniformlyElliptic (cube (0 : Vec d) 0) A →
      ∀ ν : ℝ, 0 < ν → (∀ x, symmPart (A x) = ν • (1 : Mat d)) →
      ∀ E : ℝ, homogErrorS (1 / 64) 1 0 0 A 1 ≤ E →
      ∀ e : Vec d, e ⬝ᵥ e = 1 → ∀ z : H10Function (cube (0 : Vec d) 0),
      (∀ φ : H10Function (cube (0 : Vec d) 0),
        ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A y) (e + z.grad y)) (φ.grad y) = 0) →
      fracSeminorm (1 / 4) (cube (0 : Vec d) 0) (fun x ↦ z.toH1Function.toFun x • e) ≠ ⊤ ∧
        fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ z.toH1Function.toFun x • e) ≤
          C * (E * (1 + E)) := by
  obtain ⟨C, hC, H⟩ := socomp_affine d hd
  refine ⟨C, hC, fun A hA ν hν hs E hE e he z hz ↦ ?_⟩
  set ℓ := TwoLevel.twoRemAffine (0 : Vec d) 0 e with hℓ
  have hℓfun : ℓ.toFun = fun p ↦ vecDot e p := TwoLevel.twoRemAffine_toFun 0 0 e
  have hℓgrad : ℓ.grad = fun _ ↦ e := TwoLevel.twoRemAffine_grad 0 0 e
  have hu : IsDivFormWeakSolutionOn A (cube (0 : Vec d) 0) (ℓ + z.toH1Function) 0 := fun φ ↦ by
    have h := hz φ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero]
    simpa only [H1Function.add_grad, hℓgrad] using h
  obtain ⟨h1, h2⟩ := H A hA ν hν (Filter.Eventually.of_forall hs) E hE e he (ℓ + z.toH1Function) hu
    ⟨z, by simp [H1Function.add_toFun, hℓfun]⟩ e he
  have hfun : (fun x ↦ ((ℓ + z.toH1Function).toFun x - vecDot e x) • e) =
      fun x ↦ z.toH1Function.toFun x • e := by
    funext x
    simp [H1Function.add_toFun, hℓfun]
  rw [hfun] at h1 h2
  exact ⟨h1, h2⟩

end IntermittentField
