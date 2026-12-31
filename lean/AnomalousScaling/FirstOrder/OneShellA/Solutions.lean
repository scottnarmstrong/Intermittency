module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.LocalStability.Defs.Slope
public import AnomalousScaling.FirstOrder.Defs.Quantities
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Weighted.Basic.Homogeneity
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport

/-!
# The slope matrix and arbitrary `H¹` solutions

`compareSlope` is the matrix `ξ ↦ ∇ℓ(u[ξ] - v[ξ], W')`. Here it is computed from any `H¹`
solutions `u`, `v` with the affine boundary data, which is the form used by the estimates of
`sections/13-first-order.tex`. The last lemma records the symmetric part of `a_m`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The symmetric part of `a_m` is `ν Id`. -/
theorem osa_symmPart_coeffField (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) (y : Vec d) :
    symmPart (coeffField ν m ω y) = ν • (1 : Mat d) := by
  ext i j
  simp only [symmPart, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul]
  ring

variable [NeZero d]

/-- There is a solution `F(U, ξ, 0; a)` in `H¹(U)`. -/
theorem osa_exists_solution {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hd : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) :
    ∃ u : H1Function U, IsDivFormWeakSolutionOn a U u 0 ∧
      ∃ z : H10Function U, z.toH1Function.toFun =ᵐ[volume.restrict U]
        fun y ↦ u.toFun y - vecDot ξ y := by
  obtain ⟨u, ⟨ψ, hψ⟩, -, -, hu⟩ := Weighted.exists_h1_of_isWeakSolution hU
    ((eq_solution_iff U hd a ha ξ 0 _).1 rfl)
  refine ⟨u, fun φ ↦ (hu φ).trans (congrArg Neg.neg (integral_congr_ae ?_)),
    ψ, Filter.Eventually.of_forall fun y ↦ ?_⟩
  · filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with y hy
    rw [hy]
  · rw [hψ]
    exact (add_sub_cancel_left _ _).symm

/-- A weak solution with affine boundary data agrees almost everywhere with the canonical solution. -/
theorem osa_toL2_solution {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hd : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ξ : Vec d) {u : H1Function U}
    (hu : IsDivFormWeakSolutionOn a U u 0)
    (hbc : ∃ z : H10Function U, z.toH1Function.toFun =ᵐ[volume.restrict U]
      fun y ↦ u.toFun y - vecDot ξ y) :
    (fun y ↦ vecDot ξ y + ZeroTraceSobolev.toL2 (solutionZeroTrace U hd a ha ξ 0) y)
      =ᵐ[volume.restrict U] u.toFun := by
  have : IsFiniteMeasure (volumeMeasureOn U) :=
    hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  obtain ⟨z, hz⟩ := hbc
  set ℓ := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ with hℓ
  have hzg : z.toH1Function.grad =ᵐ[volume.restrict U] fun y ↦ u.grad y - ξ := by
    have h : z.toH1Function.toFun =ᵐ[volume.restrict U] (u - ℓ).toFun := by
      filter_upwards [hz] with y hy
      rw [hy, H1Function.sub_toFun, hℓ]
      exact congrArg (u.toFun y - ·)
        (H1Function.affineOnIsSobolevRegularDomain_apply hU.isSobolevRegularDomain ξ y).symm
    filter_upwards [Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.isOpen h] with y hy
    rw [hy, H1Function.sub_grad, hℓ]
    exact congrArg (u.grad y - ·)
      (H1Function.affineOnIsSobolevRegularDomain_grad hU.isSobolevRegularDomain ξ y)
  have hcoe : ∀ φ : H10Function U, hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ))
        =ᵐ[volume.restrict U] φ.toH1Function.grad := fun φ ↦ by
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
      φ.toH1Function.coeFn_gradToHilbertVectorL2] with y h1 h2
    rw [h1, h2]
    rfl
  have hw : IsWeakSolution U a ξ 0 (ZeroTraceSobolev.ofH10Function z) := by
    intro v
    obtain ⟨φ, -, hφ⟩ := ZeroTraceSobolev.exists_h10Function hU v
    have hv : ZeroTraceSobolev.gradient v =
        ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ) := by
      rw [ZeroTraceSobolev.gradient_ofH10Function, hφ]
    rw [hv]
    have hsol := hu φ
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hsol
    have h0 : ∫ y in U, vecDot ((0 : VectorL2 U) y) (hilbertVectorL2ToVectorL2
        (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ)) y) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with y hy
      rw [hy]
      simp [vecDot]
    rw [h0, neg_zero]
    refine (integral_congr_ae ?_).trans hsol
    filter_upwards [hcoe z, hcoe φ, hzg] with y h1 h2 h3
    rw [h1, h2, h3, add_sub_cancel]
  rw [← (eq_solution_iff U hd a ha ξ 0 _).2 hw]
  have hval : ZeroTraceSobolev.toL2 (ZeroTraceSobolev.ofH10Function z)
      =ᵐ[volume.restrict U] z.toH1Function.toFun := by
    rw [ZeroTraceSobolev.toL2_ofH10Function]
    exact z.toH1Function.coeFn_toScalarL2
  filter_upwards [hval, hz] with y h1 h2
  rw [h1, h2, add_sub_cancel]

/-- `S ξ = ∇ℓ(u - v, W')` for the slope matrix `S` and any solutions `u`, `v` with the affine
data `ξ` and `(I + T)ξ`. -/
theorem osa_compareSlope_apply {U W W' : Set (Vec d)} (hUc : IsOpenBoundedConvexDomain U)
    (hWc : IsOpenBoundedConvexDomain W)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
    (hW' : IsOpen W' ∧ Bornology.IsBounded W' ∧ W'.Nonempty) (h₁ : W' ⊆ W) (h₂ : W ⊆ U)
    {aU : CoeffField d} (haU : IsUniformlyElliptic U aU)
    {aW : CoeffField d} (haW : IsUniformlyElliptic W aW) (T : Mat d) (ξ : Vec d)
    {u : H1Function U} (hu : IsDivFormWeakSolutionOn aU U u 0)
    (hubc : ∃ z : H10Function U, z.toH1Function.toFun =ᵐ[volume.restrict U]
      fun y ↦ u.toFun y - vecDot ξ y)
    {v : H1Function W} (hv : IsDivFormWeakSolutionOn aW W v 0)
    (hvbc : ∃ z : H10Function W, z.toH1Function.toFun =ᵐ[volume.restrict W]
      fun y ↦ v.toFun y - vecDot (matVecMul (1 + T) ξ) y)
    (hF : MemLp (fun y ↦ u.toFun y - v.toFun y) 2 (volume.restrict W')) :
    matVecMul (LocalStability.compareSlope hU hW hW' h₁ h₂ haU haW T) ξ =
      affineSlope W' hW' (hF.toLp _) := by
  rw [(LocalStability.eq_compareSlope_iff hU hW hW' h₁ h₂ haU haW T _).1 rfl ξ]
  refine congrArg _ (Lp.ext ((LocalStability.coeFn_compareDifference hU hW hW' h₁ h₂ haU haW T
    ξ).trans (Filter.EventuallyEq.trans ?_ hF.coeFn_toLp.symm)))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (h₁.trans h₂)
      (osa_toL2_solution hUc hU haU ξ hu hubc),
    ae_restrict_of_ae_restrict_of_subset h₁
      (osa_toL2_solution hWc hW haW _ hv hvbc)] with y h1 h2
  rw [h1, h2]

end AnomalousScaling.FirstOrder
