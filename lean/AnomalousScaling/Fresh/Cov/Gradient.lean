module

public import AnomalousScaling.Fresh.Shell.Matrix
public import Homogenization.PDE.DirichletRHS
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeNullLagrangian
import Homogenization.Geometry.ConvexDomain
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Gradient-column symmetry of Dirichlet second moments

The integration-by-parts identity used in AZ, Lemma 6.2.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

variable {d : ℕ} [NeZero d] {U : Set (Vec d)}

/-- The continuous Dirichlet matrix column agrees with the gradient of an
`H¹₀` weak solution of the one-shell equation. -/
theorem exists_oneShell_h10_weak {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (hUc : IsOpenBoundedConvexDomain U)
    (j : ShellField d) (ξ : Vec d) :
    ∃ u : H10Function U,
      IsZeroTraceDirichletRhsWeakSolution (fun _ ↦ 1) U u
        (fun x ↦ -matVecMul (j x) ξ) ∧
      (fun x ↦ matVecMul (oneShellMatrix hU j x) ξ) =ᵐ[volume.restrict U] u.toH1Function.grad := by
  let f := oneShellForcing hU.2.1 j ξ
  let z := solutionZeroTrace U hU (fun _ ↦ 1) (isUniformlyElliptic_one U) 0
    (hilbertVectorL2ToVectorL2 f)
  obtain ⟨u, _, hu⟩ := ZeroTraceSobolev.exists_h10Function hUc z
  have hgrad : (fun x ↦ (ZeroTraceSobolev.gradient z x).toVec) =ᵐ[volume.restrict U]
      u.toH1Function.grad := by
    filter_upwards [u.toH1Function.coeFn_gradToHilbertVectorL2] with x hx
    rw [← hu, hx]
    rfl
  have hvec : (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) : Vec d → Vec d)
      =ᵐ[volume.restrict U] u.toH1Function.grad :=
    (coeFn_hilbertVectorL2ToVectorL2 _).trans hgrad
  have hg : (hilbertVectorL2ToVectorL2 f : Vec d → Vec d) =ᵐ[volume.restrict U]
      fun x ↦ matVecMul (j x) ξ := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 f, coeFn_oneShellForcing hU.2.1 j ξ]
      with x h₁ h₂
    rw [h₁, show f x = _ from h₂, HilbertVec.toVec_ofVec]
  refine ⟨u, ?_, (oneShellMatrix_mulVec_ae hU j ξ).trans hgrad⟩
  intro v
  have hv : (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
      (ZeroTraceSobolev.ofH10Function v)) : Vec d → Vec d) =ᵐ[volume.restrict U]
      v.toH1Function.grad := by
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
      v.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  have h := (eq_solution_iff U hU (fun _ ↦ 1) (isUniformlyElliptic_one U) 0
    (hilbertVectorL2ToVectorL2 f) z).1 rfl (ZeroTraceSobolev.ofH10Function v)
  simp only [zero_add, show ∀ y : Vec d, matVecMul (1 : Mat d) y = y from Matrix.one_mulVec] at h ⊢
  rw [← integral_neg] at h
  refine (integral_congr_ae ?_).trans (h.trans (integral_congr_ae ?_))
  · filter_upwards [hvec, hv] with x h₁ h₂
    rw [h₁, h₂]
  · filter_upwards [hg, hv] with x h₁ h₂
    rw [h₁, h₂, vecDot_neg_left]

omit [NeZero d] in
private theorem integral_grad_mul_grad_swap [IsFiniteMeasure (volumeMeasureOn U)]
    (hU : IsOpen U) (u : H1Function U) (v : H10Function U) (a c : Fin d) :
    (∫ x in U, u.grad x a * v.toH1Function.grad x c) =
      ∫ x in U, u.grad x c * v.toH1Function.grad x a := by
  classical
  let S : Mat d := Matrix.single c a 1 - Matrix.single a c 1
  have hS : matTranspose S = -S := by
    change (Matrix.single c a 1 - Matrix.single a c 1 : Mat d).transpose = _
    rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
    exact (neg_sub _ _).symm
  have hsol := isSolenoidalOn_matVecMul_of_isPotentialOn_of_transpose_eq_neg hU hS
    u.isPotentialOn v
  have hcoord (x : Vec d) :
      vecDot (matVecMul S (u.grad x)) (v.toH1Function.grad x) =
        u.grad x a * v.toH1Function.grad x c - u.grad x c * v.toH1Function.grad x a := by
    change vecDot (S.mulVec _) _ = _
    rw [show S = _ from rfl, Matrix.sub_mulVec, Matrix.single_mulVec, Matrix.single_mulVec]
    simp [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Function.update_apply, ite_mul]
  simp_rw [hcoord] at hsol
  have hint (i j : Fin d) : IntegrableOn (fun x ↦ u.grad x i * v.toH1Function.grad x j) U :=
    (u.grad_memL2 i).integrable_mul (v.toH1Function.grad_memL2 j)
  rw [integral_sub (hint a c) (hint c a)] at hsol
  exact sub_eq_zero.mp hsol

theorem integral_oneShellMatrix_mul_swap
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (hUc : IsOpenBoundedConvexDomain U)
    (j : ShellField d) (a b c e : Fin d) :
    (∫ x in U, oneShellMatrix hU j x a b * oneShellMatrix hU j x c e) =
      ∫ x in U, oneShellMatrix hU j x c b * oneShellMatrix hU j x a e := by
  classical
  let : IsFiniteMeasure (volumeMeasureOn U) := hUc.isFiniteMeasure_restrict_volume
  obtain ⟨u, _, hu⟩ := exists_oneShell_h10_weak hU hUc j (Pi.single b 1)
  obtain ⟨v, _, hv⟩ := exists_oneShell_h10_weak hU hUc j (Pi.single e 1)
  have he (i l : Fin d) (x : Vec d) :
      matVecMul (oneShellMatrix hU j x) (Pi.single l 1) i = oneShellMatrix hU j x i l :=
    congrFun (Matrix.mulVec_single_one _ _) i
  have hpair (i l : Fin d) :
      (∫ x in U, oneShellMatrix hU j x i b * oneShellMatrix hU j x l e) =
        ∫ x in U, u.toH1Function.grad x i * v.toH1Function.grad x l := by
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with x hux hvx
    rw [← congrFun hux i, ← congrFun hvx l, he, he]
  rw [hpair a c, hpair c a, integral_grad_mul_grad_swap hU.1]

end AnomalousScaling.Fresh
