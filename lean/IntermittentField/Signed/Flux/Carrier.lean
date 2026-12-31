module

public import IntermittentField.Inviscid.Balance.Flux.Limit
public import IntermittentField.Frozen.Defs.IsSobolevPairing
public import IntermittentField.Frozen.Defs.signedGradientPairing
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# The matrix field `g_a ψ` of (e.A.DR), and its admissibility

`sections/07-inviscid.tex:186-198`, `sections/01-statements.tex:192-204`. For `a < d` and a field `ψ` on
`EuclideanSpace`, `sgfluxG ω a ψ` is the matrix field with column `a` equal to `𝐤_0ᵗψ` and all other columns zero (the
`g a ψ` of `energyMeasure_duchonRobert`). Its entries are `ivbalDual` (`sgfluxG_apply`), so for an admissible `ψ` they
lie in `H^{3γ/4}` (`ivbal_dual_admissible`) and `sgfluxG` has compact support.
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

/-- The matrix field `g a ψ` of `energyMeasure_duchonRobert`: column `a` is `𝐤_0ᵗψ`, the other columns vanish. -/
@[expose] noncomputable def sgfluxG (ω : ℤ → ShellField d) (a : Fin d)
    (ψ : EuclideanSpace ℝ (Fin d) → Vec d) : EuclideanSpace ℝ (Fin d) → Mat d :=
  fun x ↦ Matrix.of fun l c ↦ if c = a then (((coeffField 0 0 ω : CoeffField d) (WithLp.ofLp x)).transpose *ᵥ ψ x) l
    else 0

/-- The `ψ` of the flux, read on `Vec d`. -/
@[expose] def sgfluxVec (ψ : EuclideanSpace ℝ (Fin d) → Vec d) : Vec d → Vec d := fun y ↦ ψ (WithLp.toLp 2 y)

/-- Column `a` of `g a ψ` is `𝐤_0ᵗψ`. -/
theorem sgfluxG_apply_self (ω : ℤ → ShellField d) (a : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → Vec d)
    (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    sgfluxG ω a ψ x l a = ivbalDual ω (sgfluxVec ψ) l (WithLp.ofLp x) := by
  simp [sgfluxG, ivbalDual, sgfluxVec, matVecMul, matTranspose, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- The other columns of `g a ψ` vanish. -/
theorem sgfluxG_apply_ne (ω : ℤ → ShellField d) {a c : Fin d} (hc : c ≠ a)
    (ψ : EuclideanSpace ℝ (Fin d) → Vec d) (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    sgfluxG ω a ψ x l c = 0 := by
  simp [sgfluxG, hc]

/-- For an admissible `ψ` the entries of `g a ψ` lie in `H^{3γ/4}` (the multiplier bound). -/
theorem sgfluxG_hasSobolevNormLE (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (a : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → Vec d}
    (hψ : ivbalAdmissible M.gamma (sgfluxVec ψ)) (i k : Fin d) :
    ∃ C, HasSobolevNormLE (3 / 4 * M.gamma) (fun y : Vec d ↦ sgfluxG ω a ψ (WithLp.toLp 2 y) i k) C := by
  obtain ⟨C, hC⟩ := ivbal_dual_admissible M hγ hω hψ i
  have e : (3 * M.gamma / 4) = 3 / 4 * M.gamma := by ring
  rw [e] at hC
  by_cases hk : k = a
  · exact ⟨C, by simpa [← hk, sgfluxG_apply_self] using hC⟩
  · refine ⟨|0| * C + |0| * C, ?_⟩
    simpa [sgfluxG_apply_ne ω hk] using ivreg_hasSobolevNormLE_lin 0 0 hC hC

/-- `g a ψ` has compact support when `ψ` has. -/
theorem sgfluxG_hasCompactSupport (ω : ℤ → ShellField d) (a : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → Vec d}
    (hψ : HasCompactSupport (sgfluxVec ψ)) : HasCompactSupport (sgfluxG ω a ψ) := by
  have h : HasCompactSupport ψ := by
    have := hψ.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
    convert this using 1
    funext x
    rfl
  refine HasCompactSupport.intro h fun x hx ↦ ?_
  have : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
  ext l c
  simp [sgfluxG, this]

end IntermittentField
