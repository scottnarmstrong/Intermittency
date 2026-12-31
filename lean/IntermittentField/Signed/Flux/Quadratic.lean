module

public import IntermittentField.Signed.Flux.Linear
public import IntermittentField.Signed.Flux.Cutoff
import IntermittentField.Inviscid.MeasureProps.Props.Psd

/-!
# Polarization of the interior identity

`sections/07-inviscid.tex:256-260, 274-275`. The quadratic form `ξ ↦ ξ·Aξ`, `A = ∫ χ dμ`, equals
`σ₀⁻¹ 𝓘_ξ(χ) = -σ₀⁻¹ j_ξ(u_ξ ∇χ)` for every `ξ` (`ivpos_identity`). With `A` symmetric (the entries of `∫ χ dμ` are
symmetric when every `μ(E)` is positive semidefinite, `sgflux_integral_symm`), the bilinearity of the flux and the
linearity of `ξ ↦ u_ξ` give `σ₀ A_{ab} = -½(j_a(u_b∇χ) + j_b(u_a∇χ))` (`sgflux_polar_aux`).
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- The entries of `∫ g dμ` are symmetric when every `μ(E)` is positive semidefinite. -/
theorem sgflux_integral_symm {m : VectorMeasure (Vec d) (Mat d)} (hP : ∀ E, MeasurableSet E → (m E).PosSemidef)
    (hm : ∀ E, MeasurableSet E → m E = m (E ∩ closure (cube (0 : Vec d) 0))) {g : Vec d → ℝ}
    (hg : Continuous g) (a b : Fin d) : (∫ᵛ x, g x ∂•m) a b = (∫ᵛ x, g x ∂•m) b a := by
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  have h0 : m.mapRange (ivprop_asym a b).toAddMonoidHom (ivprop_asym a b).continuous = 0 :=
    VectorMeasure.ext fun E hE ↦ by
      have := (hP E hE).1.apply a b
      simp only [star_trivial] at this
      show (m E) a b - (m E) b a = 0
      rw [this, sub_self]
  have := ivprop_comp_integral hK hm (ivprop_asym a b) hg
  rw [h0, VectorMeasure.integral_zero_vectorMeasure, ivprop_asym_apply] at this
  linarith

variable [NeZero d]

/-- **Polarization** (07:256-260, 274-275): if `ξ·Aξ = σ₀⁻¹ 𝓘_ξ(χ)` for every `ξ` and `A` is symmetric, then
`σ₀ A_{ab} = -½(j_a(u_b∇χ) + j_b(u_a∇χ))` on `Ω₂`, when the inviscid limits are unique and `ξ ↦ u_ξ` is linear. -/
theorem sgflux_polar_aux (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (hU : ∀ ξ : Vec d, ∃! u, IsInviscidLimit 0 ξ ω u)
    (hlin : ∀ (a b : ℝ) (ξ η : Vec d), inviscidSolution 0 (a • ξ + b • η) ω =
      a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω)
    {χ : Vec d → ℝ} (hχ : IvposTest χ) {A : Mat d}
    (hid : ∀ ξ : Vec d, vecDot ξ (matVecMul A ξ) = σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ) (a b : Fin d)
    (hsym : A a b = A b a) :
    σ₀.1 * A a b = -(1 / 2) * (ivbalFlux M.gamma σ₀ ω (Pi.single a 1) (fun x i ↦
        inviscidSolution 0 (Pi.single b 1) ω x * fderiv ℝ χ x (basisVec i)) +
      ivbalFlux M.gamma σ₀ ω (Pi.single b 1) (fun x i ↦
        inviscidSolution 0 (Pi.single a 1) ω x * fderiv ℝ χ x (basisVec i))) := by
  set ψ : Vec d → Vec d → Vec d := fun ξ x i ↦ inviscidSolution 0 ξ ω x * fderiv ℝ χ x (basisVec i) with hψ
  have hadm ξ : ivbalAdmissible M.gamma (ψ ξ) := ivbal_I_admissible M hγ σ₀ hω (hU ξ) hχ.1 hχ.2.1 hχ.2.2
  have hI ξ : ivbalI M.gamma σ₀ ω ξ χ = -ivbalFlux M.gamma σ₀ ω ξ (ψ ξ) := rfl
  have hsum : ψ (Pi.single a 1 + Pi.single b 1) = fun x i ↦ ψ (Pi.single a 1) x i + ψ (Pi.single b 1) x i := by
    funext x i
    have := congrFun (hlin 1 1 (Pi.single a 1) (Pi.single b 1)) x
    simp only [one_smul] at this
    simp only [hψ, this, Pi.add_apply]
    ring
  have hbil := sgflux_bilinear M hγ σ₀ hω (Pi.single a 1) (Pi.single b 1) (hadm (Pi.single a 1)) (hadm (Pi.single b 1))
  have e1 (c : Fin d) : vecDot (Pi.single c 1 : Vec d) (matVecMul A (Pi.single c 1)) = A c c := by
    simp [vecDot, matVecMul, Pi.single_apply]
  have e2 (c e : Fin d) : vecDot (Pi.single c 1 : Vec d) (matVecMul A (Pi.single e 1)) = A c e := by
    simp [vecDot, matVecMul, Pi.single_apply]
  have hq : vecDot (Pi.single a 1 + Pi.single b 1 : Vec d) (matVecMul A (Pi.single a 1 + Pi.single b 1)) =
      A a a + A a b + (A b a + A b b) := by
    simp only [matVecMul_add, vecDot_add_left, vecDot_add_right, e1, e2]
    ring
  have hIab : ivbalI M.gamma σ₀ ω (Pi.single a 1 + Pi.single b 1) χ =
      -(ivbalFlux M.gamma σ₀ ω (Pi.single a 1) (ψ (Pi.single a 1)) +
        ivbalFlux M.gamma σ₀ ω (Pi.single a 1) (ψ (Pi.single b 1)) +
        (ivbalFlux M.gamma σ₀ ω (Pi.single b 1) (ψ (Pi.single a 1)) +
          ivbalFlux M.gamma σ₀ ω (Pi.single b 1) (ψ (Pi.single b 1)))) := by
    rw [hI, hsum]
    exact congrArg Neg.neg hbil
  have h1 := (hq.symm.trans (hid _))
  have h1b := congrArg (fun t ↦ σ₀.1⁻¹ * t) hIab
  have h2 := (e1 a).symm.trans (hid (Pi.single a 1))
  have h2b := congrArg (fun t ↦ σ₀.1⁻¹ * t) (hI (Pi.single a 1))
  have h3 := (e1 b).symm.trans (hid (Pi.single b 1))
  have h3b := congrArg (fun t ↦ σ₀.1⁻¹ * t) (hI (Pi.single b 1))
  beta_reduce at h1b h2b h3b
  have hs0 : σ₀.1 ≠ 0 := σ₀.2.ne'
  have key : A a b = σ₀.1⁻¹ * (-(1 / 2) * (ivbalFlux M.gamma σ₀ ω (Pi.single a 1) (ψ (Pi.single b 1)) +
      ivbalFlux M.gamma σ₀ ω (Pi.single b 1) (ψ (Pi.single a 1)))) := by
    linarith
  rw [key]
  field_simp
  rfl

end IntermittentField
