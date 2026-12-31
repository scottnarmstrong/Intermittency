module

public import IntermittentField.Second.Dirichlet.Skew
public import IntermittentField.Second.Pathwise.First

/-!
# The skew identity for `𝓡` (Step 2, `sections/10-second.tex:52`)

For antisymmetric `T ∈ C²` and `S` continuous, `∇𝓡(𝓡(2Se) ∇·T) = 2 ∇𝓡(T ∇𝓡(Se))`: this is
`∇·(b v) = ∇·(J V)` of the paper, `b = ∇·T`, `v = 𝓡(Se)`, `V = ∇v`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ}

/-- `∇𝓡` does not see null sets of `D`. -/
theorem sopath_srg_congr [NeZero d] {F G : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hG : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0)))
    (h : F =ᵐ[volume.restrict (cube (0 : Vec d) 0)] G) : shellResponseGrad F = shellResponseGrad G :=
  sodir_eq_of_pairing hF hG fun z ↦ integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

/-- `T ∇v ∈ L²(D)` for `T` continuous and `v ∈ L²`. -/
theorem sopath_memLp_mulVec {T : Vec d → Mat d} (hT : ContDiff ℝ 2 T) {v : Vec d → Vec d}
    (hv : MemLp v 2 (volume.restrict (cube (0 : Vec d) 0))) :
    MemLp (fun x ↦ T x *ᵥ v x) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  have := sopath_memLp_flux (sopath_entries_memLp_top hT) hv
  simpa only [sopath_matVecMul_eq] using this

/-- **The skew identity** `∇𝓡(𝓡(2Se) ∇·T) = 2 ∇𝓡(T ∇𝓡(Se))`, a.e. in `D`. -/
theorem sopath_skew_R [NeZero d] {T S : Vec d → Mat d} (hT : ContDiff ℝ 2 T)
    (hskew : ∀ x, (T x).transpose = -T x) (hS : ContDiff ℝ 2 S) (e : Vec d) :
    shellResponseGrad (fun x ↦ sodirR (fun y ↦ (2 : ℝ) • (S y *ᵥ e)) x • sopathDiv T x) =ᵐ[
      volume.restrict (cube (0 : Vec d) 0)] fun x ↦
      (2 : ℝ) • shellResponseGrad (fun x ↦ T x *ᵥ shellResponseGrad (fun y ↦ S y *ᵥ e) x) x := by
  have hSe : MemLp (fun y ↦ S y *ᵥ e) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    sodir_memLp_of_continuous (hS.continuous.matrix_mulVec continuous_const)
  have hG := hSe.const_smul (2 : ℝ)
  have hρ := sodir_memLp_grad (fun y ↦ S y *ᵥ e)
  obtain ⟨u, hu1, hu2⟩ := sodir_h10 (fun y ↦ (2 : ℝ) • (S y *ᵥ e))
  have hsk := sodir_skew T hT hskew u
  have h1 : shellResponseGrad (fun x ↦ sodirR (fun y ↦ (2 : ℝ) • (S y *ᵥ e)) x • sopathDiv T x) =
      shellResponseGrad (fun x ↦ u.toH1Function.toFun x • sopathDiv T x) :=
    sopath_srg_congr (sopath_memLp_mul_div hT (sopath_memLp_R _))
      (sopath_memLp_mul_div hT u.toH1Function.memL2)
      (by filter_upwards [hu1] with x hx; rw [hx])
  have hu3 : u.toH1Function.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦
      (2 : ℝ) • shellResponseGrad (fun y ↦ S y *ᵥ e) x :=
    hu2.trans (sodir_smul 2 hSe)
  have h2 : shellResponseGrad (fun x ↦ T x *ᵥ u.toH1Function.grad x) =
      shellResponseGrad (fun x ↦ (2 : ℝ) • (T x *ᵥ shellResponseGrad (fun y ↦ S y *ᵥ e) x)) :=
    sopath_srg_congr (sopath_memLp_mulVec hT (memLp_pi_iff.2 u.toH1Function.gradMemL2))
      ((sopath_memLp_mulVec hT hρ).const_smul (2 : ℝ))
      (by filter_upwards [hu3] with x hx; rw [hx, Matrix.mulVec_smul])
  have h3 : shellResponseGrad (fun x ↦ u.toH1Function.toFun x • sopathDiv T x) =
      shellResponseGrad (fun x ↦ (2 : ℝ) • (T x *ᵥ shellResponseGrad (fun y ↦ S y *ᵥ e) x)) :=
    hsk.symm.trans h2
  rw [h1, h3]
  exact sodir_smul 2 (sopath_memLp_mulVec hT hρ)

end IntermittentField
