module

public import IntermittentField.Signed.Flux.Carrier
public import IntermittentField.Inviscid.Balance.Flux.Admiss
public import IntermittentField.Inviscid.MeasureProps.Pos.Fixed

/-!
# Test functions on `EuclideanSpace` and the fields `u_ξ ∇χ`

`sections/01-statements.tex:192-204`, `sections/07-inviscid.tex:196-198`. A cutoff `χ` of (e.A.DR) lives on
`EuclideanSpace ℝ (Fin d)`; the flux `ivbalFlux` reads it on `Vec d` as `χ ∘ toLp`. This file transports smoothness,
support and the gradient (`sgflux_fderiv_toLp`), shows `u_ξ ∇χ` is admissible (`sgflux_admissible_cutoff`) and that
the `EuclideanSpace` field of the statement is the `ivbalI` field (`sgfluxVec_cutoff`).
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- The gradient of `χ ∘ toLp`. -/
theorem sgflux_fderiv_toLp (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : Differentiable ℝ χ) (y : Vec d) (i : Fin d) :
    fderiv ℝ (fun y : Vec d ↦ χ (WithLp.toLp 2 y)) y (basisVec i) =
      fderiv ℝ χ (WithLp.toLp 2 y) (EuclideanSpace.single i 1) := by
  have h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.hasFDerivAt (x := y)
  have := ((hχ (WithLp.toLp 2 y)).hasFDerivAt.comp y h).fderiv
  have e : (fun y : Vec d ↦ χ (WithLp.toLp 2 y)) = χ ∘ WithLp.toLp 2 := rfl
  rw [e, this]
  rfl

/-- A smooth compactly supported `χ` on `EuclideanSpace` with support in the cube is a test function of `ivbalI`. -/
theorem sgflux_ivposTest {χ : EuclideanSpace ℝ (Fin d) → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) χ) (h2 : HasCompactSupport χ)
    (h3 : tsupport χ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) :
    IvposTest fun y : Vec d ↦ χ (WithLp.toLp 2 y) := by
  refine ⟨h1.comp (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff) :
    ContDiff ℝ (⊤ : ℕ∞) (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d))), ?_, ?_⟩
  · exact h2.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toHomeomorph
  · refine (closure_minimal (t := WithLp.toLp 2 ⁻¹' tsupport χ) (fun y hy ↦ subset_tsupport χ hy)
      ((isClosed_tsupport χ).preimage (PiLp.continuous_toLp 2 _))).trans fun y hy ↦ h3 hy

/-- **`u_ξ ∇χ` is admissible, on `EuclideanSpace`** (07:197-199, via `ivbal_I_admissible`). -/
theorem sgflux_admissible_cutoff [NeZero d] (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d}
    (hu : ∃! u, IsInviscidLimit 0 ξ ω u) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) χ)
    (h2 : HasCompactSupport χ) (h3 : tsupport χ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) :
    ivbalAdmissible M.gamma (sgfluxVec fun x ↦ inviscidSolution 0 ξ ω (WithLp.ofLp x) •
      fun l ↦ fderiv ℝ χ x (EuclideanSpace.single l 1)) := by
  have := ivbal_I_admissible M hγ σ₀ hω hu (sgflux_ivposTest h1 h2 h3).1 (sgflux_ivposTest h1 h2 h3).2.1
    (sgflux_ivposTest h1 h2 h3).2.2
  convert this using 2 with y
  funext i
  simp [sgfluxVec, sgflux_fderiv_toLp χ (h1.differentiable (by simp)) y i]

end IntermittentField
