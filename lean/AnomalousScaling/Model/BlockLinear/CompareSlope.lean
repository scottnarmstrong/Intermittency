module

public import AnomalousScaling.Model.Core.Solution
import AnomalousScaling.Model.BlockLinear.AffineSlope
import AnomalousScaling.Model.BlockLinear.Linearity

/-!
# The slope of a difference of two solutions is a matrix

The coarse slope of AZ Definition 3.11(a) (`sections/03-renormalization.tex:204`) and the modified
slope of Definition 12.1(c) (`sections/12-local-stability.tex:43`) are both of the form
`ξ ↦ ∇ℓ(u[ξ] - v[ξ], V)` with `u[ξ] = F(U, ξ, 0; a)`, `v[ξ] = F(U', Pξ, 0; a')` and
`V ⊆ U' ⊆ U`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form

namespace AnomalousScaling.Model

/-- `ξ ↦ ∇ℓ(u[ξ] - v[ξ], V)` is given by a unique matrix. -/
theorem existsUnique_affineSlope_solution_sub {d : ℕ} [NeZero d] {U U' V : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hU' : IsOpen U' ∧ Bornology.IsBounded U' ∧ U'.Nonempty)
    (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) (hVU' : V ⊆ U') (hU'U : U' ⊆ U)
    {a a' : CoeffField d} (ha : IsUniformlyElliptic U a) (ha' : IsUniformlyElliptic U' a')
    (P : Mat d)
    (hmem : ∀ ξ, MemLp (fun x ↦ vecDot ξ x +
        ZeroTraceSobolev.toL2 (solutionZeroTrace U hU a ha ξ 0) x -
        (vecDot (matVecMul P ξ) x +
          ZeroTraceSobolev.toL2 (solutionZeroTrace U' hU' a' ha' (matVecMul P ξ) 0) x))
      2 (volume.restrict V)) :
    ∃! S : Mat d, ∀ ξ, matVecMul S ξ = affineSlope V hV ((hmem ξ).toLp _) := by
  refine existsUnique_mulVec_of_smul_add _ fun c ξ η ↦ ?_
  have hP : matVecMul P (c • ξ + η) = c • matVecMul P ξ + matVecMul P η :=
    (Matrix.mulVec_add ..).trans (congrArg (· + _) (Matrix.mulVec_smul ..))
  have hsol : ∀ {W : Set (Vec d)} (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
      {b : CoeffField d} (hb : IsUniformlyElliptic W b) (ξ η : Vec d), V ⊆ W →
      ∀ᵐ x ∂volume.restrict V,
        ZeroTraceSobolev.toL2 (solutionZeroTrace W hW b hb (c • ξ + η) 0) x =
          c * ZeroTraceSobolev.toL2 (solutionZeroTrace W hW b hb ξ 0) x +
            ZeroTraceSobolev.toL2 (solutionZeroTrace W hW b hb η 0) x := by
    intro W hW b hb ξ η h
    have hlin := solutionZeroTrace_smul_add hW hb c ξ η 0 0
    rw [smul_zero, add_zero] at hlin
    rw [hlin, map_add, map_smul]
    refine ae_restrict_of_ae_restrict_of_subset h ?_
    filter_upwards [Lp.coeFn_add (c • ZeroTraceSobolev.toL2 (solutionZeroTrace W hW b hb ξ 0))
        (ZeroTraceSobolev.toL2 (solutionZeroTrace W hW b hb η 0)),
      Lp.coeFn_smul c (ZeroTraceSobolev.toL2 (solutionZeroTrace W hW b hb ξ 0))] with x h h'
    rw [h, Pi.add_apply, h', Pi.smul_apply, smul_eq_mul]
  rw [← affineSlope_smul_add]
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [(hmem (c • ξ + η)).coeFn_toLp, (hmem ξ).coeFn_toLp, (hmem η).coeFn_toLp,
    Lp.coeFn_add (c • (hmem ξ).toLp _) ((hmem η).toLp _), Lp.coeFn_smul c ((hmem ξ).toLp _),
    hsol hU ha ξ η (hVU'.trans hU'U), hsol hU' ha' (matVecMul P ξ) (matVecMul P η) hVU']
    with x h hξ hη hadd hsmul hu hv
  rw [h, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hξ, hη, hP, hu, hv, vecDot_add_left,
    vecDot_add_left, vecDot_smul_left, vecDot_smul_left]
  ring

end AnomalousScaling.Model
