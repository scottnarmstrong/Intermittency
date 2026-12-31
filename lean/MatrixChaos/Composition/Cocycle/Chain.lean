module

public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Driver.Euler

/-! # The cocycle of the inverse flow, from the flow property

For one sample point, if `φ_{r,t} = φ_{s,t} ∘ φ_{r,s}` for `r ≤ s ≤ t`, each `φ_{s,t}` is a `C¹`
diffeomorphism and `det Dφ_{s,t} = 1`, then `Y_{r,t} = Y_{r,s} ∘ Y_{s,t}`, `det E_{s,t} = 1` and
`E_{0,t}(x) = E_{s,t}(x) E_{0,s}(Y_{s,t}(x))` (`sections/01-statements.tex:235-240`).
-/

public section

open Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

private theorem jacobian_comp_apply {A B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hA : DifferentiableAt ℝ A (B x)) (hB : DifferentiableAt ℝ B x) :
    jacobian (fun y => (A (B y) : Fin d → ℝ)) x =
      jacobian (fun y => (A y : Fin d → ℝ)) (B x) * jacobian (fun y => (B y : Fin d → ℝ)) x := by
  rw [jacobian_eq_toMatrix_fderiv (fun y => A (B y)), jacobian_eq_toMatrix_fderiv A,
    jacobian_eq_toMatrix_fderiv B, fderiv_fun_comp x hA hB, ← LinearMap.toMatrix_comp]
  rfl

/-- The Jacobian of the identity is the identity matrix. -/
theorem jacobian_id_eq_one (x : EuclideanSpace ℝ (Fin d)) :
    jacobian (fun y : EuclideanSpace ℝ (Fin d) => (y : Fin d → ℝ)) x = 1 := by
  rw [jacobian_eq_toMatrix_fderiv (fun y => y), fderiv_fun_id]
  exact LinearMap.toMatrix_id _

/-- The pointwise algebra of the cocycle. -/
theorem compE_cocycle_of_comp {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ω : Ω}
    (hdiff : ∀ s t, s ≤ t → ContDiff ℝ 1 (φ s t ω) ∧ Function.Bijective (φ s t ω) ∧
      ContDiff ℝ 1 (Function.invFun (φ s t ω)))
    (hcomp : ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → φ r t ω = φ s t ω ∘ φ r s ω)
    (hdet : ∀ s t, s ≤ t → ∀ x, (jacobian (fun y => (φ s t ω y : Fin d → ℝ)) x).det = 1)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    compInvFlow φ r t ω = compInvFlow φ r s ω ∘ compInvFlow φ s t ω ∧
      ∀ x, (compE φ s t ω x).det = 1 ∧
        compE φ 0 t ω x = compE φ s t ω x * compE φ 0 s ω (compInvFlow φ s t ω x) := by
  have key : ∀ r s t : ℝ≥0, r ≤ s → s ≤ t →
      compInvFlow φ r t ω = compInvFlow φ r s ω ∘ compInvFlow φ s t ω := by
    intro r s t hrs hst
    obtain ⟨-, hf, -⟩ := hdiff r s hrs
    obtain ⟨-, hh, -⟩ := hdiff s t hst
    obtain ⟨-, hk, -⟩ := hdiff r t (hrs.trans hst)
    funext y
    refine hk.1 ?_
    have h1 : φ r t ω (compInvFlow φ r t ω y) = y := Function.rightInverse_invFun hk.2 y
    have h2 : φ r s ω (compInvFlow φ r s ω (compInvFlow φ s t ω y)) = compInvFlow φ s t ω y :=
      Function.rightInverse_invFun hf.2 _
    have h3 : φ s t ω (compInvFlow φ s t ω y) = y := Function.rightInverse_invFun hh.2 y
    rw [h1, hcomp r s t hrs hst]
    simp only [Function.comp_apply, h2, h3]
  refine ⟨key r s t hrs hst, fun x => ?_⟩
  have hY (a b : ℝ≥0) (hab : a ≤ b) : Differentiable ℝ (compInvFlow φ a b ω) :=
    ((hdiff a b hab).2.2).differentiable one_ne_zero
  have hφd (a b : ℝ≥0) (hab : a ≤ b) : Differentiable ℝ (φ a b ω) :=
    ((hdiff a b hab).1).differentiable one_ne_zero
  have hinv (y : EuclideanSpace ℝ (Fin d)) : φ s t ω (compInvFlow φ s t ω y) = y :=
    Function.rightInverse_invFun (hdiff s t hst).2.1.2 y
  constructor
  · have h := jacobian_comp_apply (hφd s t hst (compInvFlow φ s t ω x)) (hY s t hst x)
    have hid : (fun y => (φ s t ω (compInvFlow φ s t ω y) : Fin d → ℝ)) =
        fun y : EuclideanSpace ℝ (Fin d) => (y : Fin d → ℝ) :=
      funext fun y => by rw [hinv y]
    rw [hid, jacobian_id_eq_one] at h
    have h' := congrArg Matrix.det h
    rw [det_one, det_mul, hdet s t hst, one_mul] at h'
    rw [compE, det_transpose]
    exact h'.symm
  · rw [compE, compE, compE, key 0 s t zero_le hst]
    change (jacobian (fun y => (compInvFlow φ 0 s ω (compInvFlow φ s t ω y) : Fin d → ℝ)) x)ᵀ = _
    rw [jacobian_comp_apply (hY 0 s zero_le _) (hY s t hst x), transpose_mul]

end MatrixChaos
