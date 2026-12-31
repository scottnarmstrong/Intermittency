module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Pullback.Solution
public import AnomalousScaling.Weighted.Basic.Affine
public import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Two solutions with the same boundary data (08:201)

For two coefficient fields `a, a'` on a cube `D = z + □_m` (`exjwin_pair_cube`; `exjwin_pair` is the case `□_0`) and `ξ`, the solutions `u = ℓ_ξ + ψ`, `v = ℓ_ξ + ψ'` of
`∇·a∇u = 0`, `∇·a'∇v = 0`, built as `H¹` functions with `u - v = ψ - ψ'` in `H¹₀(D)` as structures
(`exjwin_pair`), as required by `exrepl_energy`; and they are the `u^ν_0[ξ]`: `u =ᵐ solutionFun`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The solutions `u = ℓ_ξ + ψ`, `v = ℓ_ξ + ψ'` of the equations of `a` and `a'` in any cube `z + □_m`, with
`u - v = ψ - ψ'` a function of `H¹₀` as a structure. -/
theorem exjwin_pair_cube (z : Vec d) (m : ℤ) (a a' : CoeffField d) (ha : IsUniformlyElliptic (cube z m) a)
    (ha' : IsUniformlyElliptic (cube z m) a') (ξ : Vec d) :
    ∃ u v : H1Function (cube z m),
      IsDivFormWeakSolutionOn a (cube z m) u 0 ∧ IsDivFormWeakSolutionOn a' (cube z m) v 0 ∧
      (∃ w : H10Function (cube z m), w.toH1Function = u - v) ∧
      u.toFun =ᵐ[volume.restrict (cube z m)] TwoLevel.solutionFun (cube z m) (cube_isDomain z m) a ha ξ 0 ∧
      u.grad =ᵐ[volume.restrict (cube z m)] solutionGrad (cube z m) (cube_isDomain z m) a ha ξ 0 ∧
      v.toFun =ᵐ[volume.restrict (cube z m)] TwoLevel.solutionFun (cube z m) (cube_isDomain z m) a' ha' ξ 0 := by
  set D := cube z m with hD
  have hconv : IsOpenBoundedConvexDomain D := by
    have := isOpenBoundedConvexDomain_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) z m
    rwa [compare_rotCube_one] at this
  have : IsFiniteMeasure (volumeMeasureOn D) := hconv.isBoundedDomain.isFiniteMeasure_restrict_volume
  set ℓ := H1Function.affineOnIsSobolevRegularDomain hconv.isSobolevRegularDomain ξ with hℓ
  -- one solution `ℓ + ψ`
  have key : ∀ (b : CoeffField d) (hb : IsUniformlyElliptic D b), ∃ ψ : H10Function D,
      IsDivFormWeakSolutionOn b D (ℓ + ψ.toH1Function) 0 ∧
      (ℓ + ψ.toH1Function).toFun =ᵐ[volume.restrict D] TwoLevel.solutionFun D (cube_isDomain z m) b hb ξ 0 ∧
      (ℓ + ψ.toH1Function).grad =ᵐ[volume.restrict D] solutionGrad D (cube_isDomain z m) b hb ξ 0 := by
    intro b hb
    obtain ⟨u, ⟨ψ, hψ⟩, hfun, hgr, hu⟩ := Weighted.exists_h1_of_isWeakSolution hconv
      ((eq_solution_iff D (cube_isDomain z m) b hb ξ 0 _).1 rfl)
    have hfe : (ℓ + ψ.toH1Function).toFun = u.toFun := by
      rw [hψ]
      funext x
      change ℓ.toFun x + ψ.toH1Function.toFun x = _
      rw [hℓ, H1Function.affineOnIsSobolevRegularDomain_apply]
      rfl
    have hg : (ℓ + ψ.toH1Function).grad =ᵐ[volume.restrict D] u.grad :=
      Algsuperdiff.Section4.Provider.ExcessDecay.grad_ae_eq_of_toFun_ae_eq hconv.isOpen _ _
        (Filter.EventuallyEq.of_eq hfe)
    refine ⟨ψ, fun φ ↦ ?_, (Filter.EventuallyEq.of_eq hfe).trans hfun, hg.trans hgr⟩
    rw [integral_congr_ae (g := fun x ↦ vecDot (matVecMul (b x) (u.grad x)) (φ.toH1Function.grad x))
      (by filter_upwards [hg] with x hx; rw [hx])]
    refine (hu φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict D)] with x hx
    rw [hx]
  obtain ⟨ψ₁, h1, h1', h1''⟩ := key a ha
  obtain ⟨ψ₂, h2, h2', -⟩ := key a' ha'
  refine ⟨_, _, h1, h2, ⟨ψ₁ - ψ₂, ?_⟩, h1', h1'', h2'⟩
  have e : (ψ₁ - ψ₂).toH1Function = ψ₁.toH1Function + (-1 : ℝ) • ψ₂.toH1Function := rfl
  rw [e]
  apply H1Function.ext
  · funext x
    simp [H1Function.sub_toFun]
    ring
  · funext x
    simp [H1Function.sub_grad]
    module

/-- The solutions `u = ℓ_ξ + ψ`, `v = ℓ_ξ + ψ'` of the equations of `a` and `a'` in `□_0`, with `u - v = ψ - ψ'`
a function of `H¹₀` as a structure. -/
theorem exjwin_pair (a a' : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a)
    (ha' : IsUniformlyElliptic (cube (0 : Vec d) 0) a') (ξ : Vec d) :
    ∃ u v : H1Function (cube (0 : Vec d) 0),
      IsDivFormWeakSolutionOn a (cube 0 0) u 0 ∧ IsDivFormWeakSolutionOn a' (cube 0 0) v 0 ∧
      (∃ w : H10Function (cube (0 : Vec d) 0), w.toH1Function = u - v) ∧
      u.toFun =ᵐ[volume.restrict (cube 0 0)] TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) a ha ξ 0 ∧
      u.grad =ᵐ[volume.restrict (cube 0 0)] solutionGrad (cube 0 0) (cube_isDomain 0 0) a ha ξ 0 ∧
      v.toFun =ᵐ[volume.restrict (cube 0 0)] TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) a' ha' ξ 0 :=
  exjwin_pair_cube 0 0 a a' ha ha' ξ

end IntermittentField
