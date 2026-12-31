module

public import AnomalousScaling.Weighted.Defs.Homogeneity
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Basic.Affine
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Normalizing the robust solutions

The normalization by (C_\chi) in the proof of AZ Lemma l.wt.leaf, 08:662.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

/-- An affine solution of unit slope divided by (C_\chi) is admissible at unit
size on the parent. Its gradient gives exactly the normalized cell moment. -/
theorem exists_leaf_normalized_solution {d : ℕ} [NeZero d] (σ : ℤ → ℝ) (Cδ : ℝ)
    (w : Window d) {a : CoeffField d} (ha : IsUniformlyElliptic w.carrier a)
    (ξ : Vec d) (hξ : vecNorm ξ = 1) :
    ∃ u : H1Function w.carrier,
      IsAdmissiblePair w a u (fun _ ↦ 0) ∧
      normalizedSize σ Cδ w.scale w.carrier u.toFun (fun _ ↦ 0) ≤ 1 ∧
      (fun x ↦ chiConstant d • u.grad x) =ᵐ[volume.restrict w.carrier]
        solutionGrad w.carrier (isDomain_window w) a ha ξ 0 := by
  let W := w.carrier
  have hW := isOpenBoundedConvexDomain_rotCube w.rot.2 w.centre w.scale
  have hSol := (eq_solution_iff W (isDomain_window w) a ha ξ 0 _).1 rfl
  obtain ⟨U, _, hfun, hgrad, hweak⟩ := exists_h1_of_isWeakSolution hW hSol
  have hadm : IsAdmissiblePair w a U (fun _ ↦ 0) := by
    refine ⟨MemLp.zero', fun φ ↦ ?_⟩
    refine (hweak φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict W)] with x hx
    exact congrArg (fun z : Vec d ↦ vecDot z (φ.toH1Function.grad x)) hx
  have hχ : 0 < chiConstant d :=
    add_pos_of_pos_of_nonneg (inv_pos.2 (Real.sqrt_pos.2 (by norm_num))) (Real.sqrt_nonneg _)
  let u := (chiConstant d)⁻¹ • U
  refine ⟨u, ?_, ?_, ?_⟩
  · have h := hadm.smul (chiConstant d)⁻¹
    change IsAdmissiblePair w a u (fun _ ↦ (0 : Vec d))
    have hz : (fun y : Vec d ↦ (chiConstant d)⁻¹ • (0 : Vec d)) = fun _ ↦ 0 :=
      funext fun _ ↦ smul_zero _
    exact hz ▸ h
  · have H := normalizedSize_solution_le σ Cδ w ha ξ hfun
    rw [hξ, mul_one] at H
    change normalizedSize σ Cδ w.scale w.carrier
      (fun x ↦ (chiConstant d)⁻¹ * U.toFun x) (fun _ ↦ 0) ≤ 1
    have Hs := normalizedSize_smul σ Cδ w.scale w.carrier
      (inv_pos.2 hχ) U.toFun (fun _ ↦ 0)
    simp only [smul_zero] at Hs
    rw [Hs]
    refine (mul_le_mul_right H _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hχ.le), inv_mul_cancel₀ hχ.ne', ENNReal.ofReal_one]
  · filter_upwards [hgrad] with x hx
    change chiConstant d • ((chiConstant d)⁻¹ • U.grad x) = _
    rw [smul_inv_smul₀ hχ.ne']
    exact hx

end AnomalousScaling.Weighted
