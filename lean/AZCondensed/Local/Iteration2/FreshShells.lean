module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.freshTensor
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Series.Realization
import AZCondensed.Prelim.AffineFit.Residual
import Homogenization.PDE.DirichletRHS
import Mathlib.LinearAlgebra.Prod

/-!
# Finite shell representation of the fresh tensor

The affine part is harmonic for a scalar constant coefficient. The zero-trace
correction is the sum of the individual Poisson responses, divided by the diffusivity.

Adapted from `AnomalousScaling/Fresh/Shell/Displays.lean` (finite-shell argument).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Local.Iteration2

variable {d : ℕ}

private theorem solutionZeroTrace_scalar_identity [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U) {σ : ℝ} (hσ : 0 < σ)
    (hA : IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d)))
    (hI : IsUniformlyElliptic U (fun _ ↦ (1 : Mat d))) (e : Vec d) (f : VectorL2 U) :
    solutionZeroTrace U hU _ hA e f = σ⁻¹ • solutionZeroTrace U hU _ hI 0 f := by
  let G := (hilbertVectorL2ToVectorL2 (U := U)).comp ZeroTraceSobolev.gradient
  let w := solutionZeroTrace U hU _ hI 0 f
  symm
  apply (eq_solution_iff U hU _ hA e f _).2
  intro v
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  obtain ⟨v₀, -, hv₀⟩ := Model.exists_h10Function_of_isOpen hU.1 v
  have hv : G v =ᵐ[volume.restrict U] v₀.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v),
      v₀.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
    change hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x = _
    rw [h₁, ← hv₀, h₂]
    exact HilbertVec.toVec_ofVec _
  have hzero : (∫ x in U, vecDot (σ • e) (G v x)) = 0 :=
    (integral_congr_ae (hv.mono fun _ hx ↦ congrArg (vecDot (σ • e)) hx)).trans
      (integral_vecDot_const_zeroTraceGrad_eq_zero v₀ (σ • e))
  have hrewrite : (fun x ↦ vecDot (matVecMul (σ • (1 : Mat d))
      (e + G (σ⁻¹ • w) x)) (G v x)) =ᵐ[volume.restrict U]
      fun x ↦ vecDot (σ • e) (G v x) + vecDot (G w x) (G v x) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul σ⁻¹ (G w)] with x hx
    rw [hx, Pi.smul_apply, smul_matVecMul,
      show matVecMul (1 : Mat d) _ = _ from Matrix.one_mulVec _,
      smul_add, smul_inv_smul₀ hσ.ne', vecDot_add_left]
  change (∫ x in U, vecDot (matVecMul (σ • (1 : Mat d))
    (e + G (σ⁻¹ • w) x)) (G v x)) = -∫ x in U, vecDot (f x) (G v x)
  rw [integral_congr_ae hrewrite,
    integral_add (integrableOn_vecDot_of_memVectorL2 (memLp_const (σ • e)) (Lp.memLp (G v)))
      (integrableOn_vecDot_of_memVectorL2 (Lp.memLp (G w)) (Lp.memLp (G v))),
    hzero, zero_add]
  simpa only [G, ContinuousLinearMap.comp_apply, zero_add,
    show ∀ a : Vec d, matVecMul (1 : Mat d) a = a from Matrix.one_mulVec] using
    (eq_solution_iff U hU _ hI 0 f w).1 rfl v

/-- Equation (4.1). On the cube, the action of the fresh tensor is the sum of the single-shell
fields above the lower cutoff, scaled by the reciprocal homogenized diffusivity. -/
theorem freshTensor_mulVec_eq_sum_oneShellTensor_of_inputs
    (hDirichlet : ∀ [NeZero d] (U : Set (Vec d))
      (hU : IsOpen U ∧ Bornology.IsBounded U),
      (∀ (a : CoeffField d) (ha : IsUniformlyElliptic U a),
        IsLinearMap ℝ (fun t : Vec d × VectorL2 U ↦ solutionZeroTrace U hU a ha t.1 t.2)) ∧
      (let A := {a : Lp (Mat d) 2 (volume.restrict U) // IsUniformlyElliptic U a}
       @Measurable (Vec d × VectorL2 U × A) (ZeroTraceSobolev U) (borel _) (borel _)
         (fun t ↦ solutionZeroTrace U hU t.2.2.1 t.2.2.2 t.1 t.2.1)) ∧
      ∀ (a : CoeffField d) (_ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U),
        ∃! w : ZeroTraceSobolev U, IsWeakSolution U a ξ g w)
    (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d) (e : Vec d) :
    letI := neZero_of_model M
    ∀ᵐ y ∂volume.restrict (cube z m),
      matVecMul (freshTensor M z m g ω y) e =
        (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, matVecMul (oneShellTensor z m (ω k) y) e := by
  have := neZero_of_model M
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let σ := sigmaBar M (m - g)
  have hσ : 0 < σ := (Annealed.sigmaBar M (m - g)).2
  let s := Finset.Ioc (m - (g : ℤ)) m
  have hI : IsUniformlyElliptic U (fun _ ↦ (1 : Mat d)) := by
    simpa only [one_smul] using Prelim.scalarIdentity_isUniformlyElliptic one_pos U
  let A := (IsLinearMap.mk' _ ((hDirichlet U hU).1 (fun _ ↦ 1) hI)).comp
    (LinearMap.inr ℝ (Vec d) (VectorL2 U))
  let G := (hilbertVectorL2ToVectorL2 (U := U)).comp ZeroTraceSobolev.gradient
  have hcols (j : Fin d) : ∀ᵐ y ∂volume.restrict U,
      (fun i ↦ freshTensor M z m g ω y i j) =
        σ⁻¹ • ∑ k ∈ s, fun i ↦ oneShellTensor z m (ω k) y i j := by
    let ξ : Vec d := Pi.single j 1
    let p (k : ℤ) (y : Vec d) := matVecMul (ω k y) ξ
    have hp (k : ℤ) : MemLp (p k) 2 (volume.restrict U) := by
      have hc : Continuous (p k) := by
        simp only [p, ξ, matVecMul_single]
        refine continuous_pi fun i ↦ ?_
        exact (continuous_apply j).comp ((continuous_apply i).comp (ω k).1.1.continuous)
      obtain ⟨C, hC⟩ := hU.2.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
      exact MemLp.of_bound hc.aestronglyMeasurable C
        (ae_restrict_of_ae_restrict_of_subset subset_closure
          (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
    let P (k : ℤ) := (hp k).toLp (p k)
    have hP (hf : MemLp (fun y ↦ matVecMul (ShellField.sum s ω y) ξ) 2 (volume.restrict U)) :
        hf.toLp _ = ∑ k ∈ s, P k := by
      apply Lp.ext
      filter_upwards [hf.coeFn_toLp, Lp.coeFn_fun_finsetSum s P,
        (ae_ball_iff s.countable_toSet).2 fun k _ ↦ (hp k).coeFn_toLp] with y hy hsum hterms
      rw [hy, hsum, ShellField.sum_apply]
      change (∑ k ∈ s, ω k y).mulVec ξ = ∑ k ∈ s, P k y
      rw [Matrix.sum_mulVec]
      exact Finset.sum_congr rfl fun k hk ↦ (hterms k hk).symm
    have hw : freshSolutionZeroTrace M z m g ω ξ = σ⁻¹ • ∑ k ∈ s, A (P k) := by
      unfold freshSolutionZeroTrace
      dsimp only
      rw [solutionZeroTrace_scalar_identity hU hσ _ hI, hP]
      change σ⁻¹ • A (∑ k ∈ s, P k) = _
      rw [map_sum]
    change ∀ᵐ y ∂volume.restrict U, G (freshSolutionZeroTrace M z m g ω ξ) y = _
    rw [hw, map_smul, map_sum]
    filter_upwards [Lp.coeFn_smul σ⁻¹ (∑ k ∈ s, G (A (P k))),
      Lp.coeFn_fun_finsetSum s (fun k ↦ G (A (P k)))] with y hsmul hsum
    rw [hsmul, Pi.smul_apply, hsum]
    rfl
  change ∀ᵐ y ∂volume.restrict U, matVecMul (freshTensor M z m g ω y) e =
    σ⁻¹ • ∑ k ∈ s, matVecMul (oneShellTensor z m (ω k) y) e
  filter_upwards [ae_all_iff.2 hcols] with y hy
  have hy' : freshTensor M z m g ω y = σ⁻¹ • ∑ k ∈ s, oneShellTensor z m (ω k) y := by
    ext i j
    simpa only [Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply] using
      congrFun (hy j) i
  rw [hy', smul_matVecMul]
  exact congrArg (σ⁻¹ • ·) (Matrix.sum_mulVec s _ e)

end AZCondensed.Local.Iteration2
