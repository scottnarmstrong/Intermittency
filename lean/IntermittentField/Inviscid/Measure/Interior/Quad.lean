module

public import IntermittentField.Inviscid.Measure.Assembly.Polar
import IntermittentField.Frozen.gradMatrix_ae_eq_iff

/-!
# The pre-limit matrix `(ν/σ̄_0(ν)) ∫_D χ JᵗJ` and its quadratic form (Step 1 of Theorem 3.1(d))

`ivmeasC_A M ν ω χ` is the matrix `∫ χ dMg^ν` of 07:248. Its quadratic form in `ξ` is
`∫ χ dq^ν_ξ = σ̄_0(ν)⁻¹ ∫_D χ ν|∇u^ν_0[ξ]|²` (`ivmeasC_quad`), since `J ξ = ∇u[ξ]` a.e.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `∫ χ dMg^ν = (ν/σ̄_0(ν)) ∫_D χ JᵗJ` (the matrix of the first convergence in (e.A.measure)). -/
@[expose] noncomputable def ivmeasC_A (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (χ : Vec d → ℝ) : Mat d :=
  (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) • Matrix.of fun a b ↦
    ∫ x in cube (0 : Vec d) 0, χ x * ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b

theorem ivmeasC_A_apply (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (χ : Vec d → ℝ)
    (a b : Fin d) : ivmeasC_A M ν ω χ a b = ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
      ∫ x in cube (0 : Vec d) 0, χ x * ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b := rfl

/-- `ξ · (∫ χ dMg^ν) ξ = ∫ χ dq^ν_ξ`. -/
theorem ivmeasC_quad (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) {χ : Vec d → ℝ}
    (hχ : Continuous χ) (ξ : Vec d) :
    vecDot ξ (matVecMul (ivmeasC_A M ν ω χ) ξ) = ∫ x, χ x ∂ivmeasB_q M ν ω ξ := by
  rw [ivmeasB_integral_q]
  set c := ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0
  have hae : ∀ᵐ y ∂volume.restrict (ball (0 : Vec d) (1 / 2)), ivmeasB_f M ν ω ξ y * χ y =
      ∑ a, ∑ b, ξ a * ξ b * (c * (χ y * ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b)) := by
    rw [← ivmeasA_cube_zero]
    filter_upwards [(gradMatrix_ae_eq_iff ν.2 0 ω _).1 Filter.EventuallyEq.rfl ξ] with y hy
    have : vecNormSq (ivbalGrad ν ω ξ y) = ∑ a, ∑ b, ξ a * ξ b *
        ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b := by
      rw [show ivbalGrad ν ω ξ y = matVecMul (gradMatrix ν.2 0 ω y) ξ from hy.symm]
      simp only [vecNormSq, vecDot, matVecMul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    unfold ivmeasB_f
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [integral_congr_ae hae, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (ivmeasB_integrable_entry M ν ω a b hχ).const_mul _ |>.mono_measure le_rfl]
  simp only [vecDot, matVecMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ ((ivmeasB_integrable_entry M ν ω a b hχ).const_mul _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [integral_const_mul]
  rw [ivmeasC_A_apply, ← ivmeasA_cube_zero]
  ring

end IntermittentField
