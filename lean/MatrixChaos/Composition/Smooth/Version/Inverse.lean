module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # A `C¹`-invertible `C^n` map has a `C^n` inverse

If `f` is a bijection of `ℝ^d` of class `C^n` (`n ≥ 1`) whose inverse `Function.invFun f` is of class
`C¹`, then `Function.invFun f` is of class `C^n`: the derivative of `f` is invertible at every point
(chain rule applied to the two-sided inverse), so Mathlib's easy half of the inverse function theorem
(`Homeomorph.contDiff_symm`) applies. This is the passage from the `C^∞` flow to its `C^∞` inverse
(`sections/01-statements.tex:235-240`).
-/

public section

open Function
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- A bijective `C^n` map of `ℝ^d` with `C¹` inverse has a `C^n` inverse. -/
theorem contDiff_invFun_of_bijective {n : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hn : 1 ≤ n) (hf : ContDiff ℝ n f)
    (hb : Bijective f) (hg : ContDiff ℝ 1 (invFun f)) : ContDiff ℝ n (invFun f) := by
  have hl : LeftInverse (invFun f) f := leftInverse_invFun hb.1
  have hr : RightInverse (invFun f) f := rightInverse_invFun hb.2
  have hf1 : ContDiff ℝ 1 f := hf.of_le hn
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toEquiv := Equiv.mk f (invFun f) hl hr
      continuous_toFun := hf1.continuous
      continuous_invFun := hg.continuous }
  have hdf (x) : HasFDerivAt f (fderiv ℝ f x) x := (hf1.differentiable one_ne_zero x).hasFDerivAt
  have hdg (y) : HasFDerivAt (invFun f) (fderiv ℝ (invFun f) y) y :=
    (hg.differentiable one_ne_zero y).hasFDerivAt
  have h₁ (x) : (fderiv ℝ (invFun f) (f x)).comp (fderiv ℝ f x) = .id ℝ _ := by
    refine ((hdg (f x)).comp x (hdf x)).unique ?_
    rw [show invFun f ∘ f = id from funext hl]
    exact hasFDerivAt_id x
  have h₂ (x) : (fderiv ℝ f x).comp (fderiv ℝ (invFun f) (f x)) = .id ℝ _ := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (invFun f (f x)) := by rw [hl x]; exact hdf x
    refine (hf'.comp (f x) (hdg (f x))).unique ?_
    rw [show f ∘ invFun f = id from funext hr]
    exact hasFDerivAt_id (f x)
  let f₀' (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℝ f x) (fderiv ℝ (invFun f) (f x))
      (fun v => by simpa using congrArg (fun L => L v) (h₁ x))
      (fun v => by simpa using congrArg (fun L => L v) (h₂ x))
  exact e.contDiff_symm (f₀' := f₀') (fun x => hdf x) hf

/-- **Reduction to the flows started at time `0`.** If `φ_{0,t} = φ_{s,t} ∘ φ_{0,s}` for `0 ≤ s ≤ t`, every
`φ_{s,t}` is a `C¹` diffeomorphism, and every `φ_{0,t}` is of class `C^n`, then so are `φ_{s,t}` and
its inverse: `φ_{s,t} = φ_{0,t} ∘ φ_{0,s}⁻¹`. -/
theorem contDiff_of_zero_start {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {φ : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hflow : ∀ s t, s ≤ t → φ 0 t = φ s t ∘ φ 0 s)
    (hdiff : ∀ s t, s ≤ t → ContDiff ℝ 1 (φ s t) ∧ Bijective (φ s t) ∧ ContDiff ℝ 1 (invFun (φ s t)))
    (h0 : ∀ t, ContDiff ℝ n (φ 0 t)) {s t : ℝ≥0} (hst : s ≤ t) :
    ContDiff ℝ n (φ s t) ∧ ContDiff ℝ n (invFun (φ s t)) := by
  have hg : ContDiff ℝ n (invFun (φ 0 s)) :=
    contDiff_invFun_of_bijective hn (h0 s) (hdiff 0 s zero_le).2.1 (hdiff 0 s zero_le).2.2
  have hφ : φ s t = φ 0 t ∘ invFun (φ 0 s) := by
    funext y
    obtain ⟨x, rfl⟩ := (hdiff 0 s zero_le).2.1.2 y
    rw [Function.comp_apply, leftInverse_invFun (hdiff 0 s zero_le).2.1.1 x]
    exact (congrFun (hflow s t hst) x).symm
  have hc : ContDiff ℝ n (φ s t) := hφ ▸ (h0 t).comp hg
  exact ⟨hc, contDiff_invFun_of_bijective hn hc (hdiff s t hst).2.1 (hdiff s t hst).2.2⟩

end MatrixChaos
