module

public import IntermittentField.Frozen.Defs.gradMatrix
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import IntermittentField.Frozen.gradMatrix_ae_eq_iff
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Solution

/-! # Covariance of the viscous gradient matrix under orthogonal maps preserving `□_0`

AZ Lemma 5.1(b) (pullback) for the matrix field `J_0`: for `R ∈ O(d)` preserving `D = □_0`, a.e. on `D`,
`J^ν_0[ω^{R,0}](x) = Rᵗ J^ν_0[ω](Rx) R`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `J_0(ω^{R,0})(x) = Rᵗ J_0(ω)(Rx) R` a.e. on `D`, for `R ∈ O(d)` preserving `D`. -/
theorem ivpropA_gradMatrix_conj {ν : ℝ} (hν : 0 < ν) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hpres : ∀ x : Vec d, matVecMul R x ∈ cube 0 0 ↔ x ∈ cube 0 0) (ω : ℤ → ShellField d) :
    (fun x ↦ R.transpose * gradMatrix hν 0 ω (matVecMul R x) * R) =ᵐ[volume.restrict (cube 0 0)]
      gradMatrix hν 0 (envPull R 0 ω) := by
  have hC := cube_isDomain (0 : Vec d) 0
  have hD := isOpenBoundedConvexDomain_cube_zero (d := d) 0
  have ha := coeffField_isUniformlyElliptic hν 0 ω hC.2.1
  have ha' := coeffField_isUniformlyElliptic hν 0 (envPull R 0 ω) hC.2.1
  have heq := rigidPull_coeffField hR 0 ν 0 ω
  have hV : cube (0 : Vec d) 0 = (fun x ↦ matVecMul R (x + 0)) ⁻¹' cube 0 0 := by
    ext x; simp only [Set.mem_preimage, add_zero, hpres]
  have hmp := measurePreserving_cubeMotion hR 0 hV
  have hg : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
      (0 : VectorL2 (cube (0 : Vec d) 0)) x = rigidPullVec R 0 (0 : VectorL2 (cube (0 : Vec d) 0)) x := by
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) 0)),
      hmp.quasiMeasurePreserving.ae
        (Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) 0)))] with x h1 h2
    rw [h1, rigidPullVec, h2]
    exact (Matrix.mulVec_zero (matTranspose R)).symm
  refine (gradMatrix_ae_eq_iff hν 0 (envPull R 0 ω)
    (fun x ↦ R.transpose * gradMatrix hν 0 ω (matVecMul R x) * R)).2 fun ξ ↦ ?_
  have h1 := (solution_rigidPull hR 0 hD hD hV hC hC ha (by rw [heq]; exact ha')
    (matVecMul R ξ) 0 0 hg).2
  have h2 := hmp.quasiMeasurePreserving.ae
    (((gradMatrix_ae_eq_iff hν 0 ω _).1 Filter.EventuallyEq.rfl) (matVecMul R ξ))
  have key : ∀ (b : CoeffField d) (hb : IsUniformlyElliptic (cube (0 : Vec d) 0) b),
      b = coeffField ν 0 (envPull R 0 ω) →
        solutionGrad (cube (0 : Vec d) 0) hC b hb (matVecMul (matTranspose R) (matVecMul R ξ)) 0 =
          solutionGrad (cube (0 : Vec d) 0) hC (coeffField ν 0 (envPull R 0 ω)) ha'
            (matVecMul (matTranspose R) (matVecMul R ξ)) 0 := by
    rintro b hb rfl
    rfl
  filter_upwards [h1, h2] with x hx1 hx2
  rw [key _ _ heq, matVecMul_transpose_matVecMul hR] at hx1
  simp only [add_zero] at hx1 hx2
  rw [hx1, ← hx2]
  change (R.transpose * gradMatrix hν 0 ω (matVecMul R x) * R).mulVec ξ =
    R.transpose.mulVec ((gradMatrix hν 0 ω (matVecMul R x)).mulVec (R.mulVec ξ))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end IntermittentField
