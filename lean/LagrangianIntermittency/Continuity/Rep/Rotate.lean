module

public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep
public import AnomalousScaling.Frozen.rotCube_isDomain
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Prelim.Pullback.Solution

/-!
# The continuous representative on a rotated cube, by pulling back to `□_l`

If `u'` is the continuous representative of `F(□_l, Rᵗξ, 0; a^{R,x})`, then
`z ↦ u'(Rᵗ(z - Rx)) + ξ·Rx` is the continuous representative of `F(R(x + □_l), ξ, 0; a)`
(`solution_rigidPull`, with the inverse motion `S z = Rᵗ(z + -Rx)` pulling a.e. statements on
`R(x + □_l)` back to `□_l`).
-/

public section

namespace LagrangianIntermittency.Continuity

open AnomalousScaling Homogenization MeasureTheory LagrangianIntermittency
open DivergenceFormProcess.Form

variable {d : ℕ}

/-- Pull a continuous representative on `□_l` back to one on `R(x + □_l)`. -/
theorem lirep_rotCube_of_cube [NeZero d] {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a)
    (ξ : Vec d) {u' : Vec d → ℝ}
    (hu' : IsContinuousRep (cube (0 : Vec d) l) (cube_isDomain 0 l) (rigidPull R x a)
      (IsUniformlyElliptic.rigidPull hR (cube_zero_eq_preimage_rotCube hR x l) ha)
      (matVecMul (matTranspose R) ξ) u') :
    IsContinuousRep (rotCube R x l) (rotCube_isDomain hR x l) a ha ξ
      (fun z ↦ u' (matVecMul (matTranspose R) (z + -matVecMul R x)) + vecDot ξ (matVecMul R x)) := by
  set S : Vec d → Vec d := fun z ↦ matVecMul (matTranspose R) (z + -matVecMul R x) with hS
  have hT := cube_zero_eq_preimage_rotCube hR x l
  have hTS : ∀ z, matVecMul R (S z + x) = z := fun z ↦ by
    simp only [hS]
    rw [show matVecMul R (matVecMul (matTranspose R) (z + -matVecMul R x) + x) =
        matVecMul R (matVecMul (matTranspose R) (z + -matVecMul R x)) + matVecMul R x from
      Matrix.mulVec_add R _ x, matVecMul_matVecMul_transpose hR, neg_add_cancel_right]
  have hSmem : ∀ z, S z ∈ cube (0 : Vec d) l ↔ z ∈ rotCube R x l := fun z ↦ by
    rw [hT, Set.mem_preimage, hTS]
  have hSc : Continuous S :=
    ((Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional).comp
      (continuous_id.add continuous_const)
  have hdot : ∀ w, vecDot (matVecMul (matTranspose R) ξ) w = vecDot ξ (matVecMul R w) := fun w ↦ by
    conv_lhs => rw [← matVecMul_transpose_matVecMul hR w]
    exact vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) ξ _
  have hSmp : MeasureTheory.MeasurePreserving S (volume.restrict (rotCube R x l))
      (volume.restrict (cube (0 : Vec d) l)) := by
    refine measurePreserving_cubeMotion (orthogonal_transpose_mem hR) (-matVecMul R x) ?_
    ext z
    rw [Set.mem_preimage, hSmem]
  refine ⟨hu'.1.comp hSc |>.add continuous_const, fun z hz ↦ ?_, ?_⟩
  · have h := hu'.2.1 (S z) (fun h ↦ hz ((hSmem z).1 h))
    change u' (S z) + vecDot ξ (matVecMul R x) = vecDot ξ z
    rw [h, hdot, hS, matVecMul_matVecMul_transpose hR]
    change dotProduct ξ (z + -matVecMul R x) + dotProduct ξ (matVecMul R x) = dotProduct ξ z
    rw [dotProduct_add, dotProduct_neg]
    ring
  · have hsol := (solution_rigidPull hR x (isOpenBoundedConvexDomain_rotCube hR x l)
      (isOpenBoundedConvexDomain_cube_zero l) hT (rotCube_isDomain hR x l) (cube_isDomain 0 l) ha
      (IsUniformlyElliptic.rigidPull hR hT ha) ξ 0 0 ?_).1
    · have h1 := hSmp.quasiMeasurePreserving.ae (hu'.2.2.and hsol)
      filter_upwards [h1] with z hz
      obtain ⟨hz1, hz2⟩ := hz
      change u' (S z) + vecDot ξ (matVecMul R x) = vecDot ξ z +
        ZeroTraceSobolev.toL2 (solutionZeroTrace _ (rotCube_isDomain hR x l) a ha ξ 0) z
      rw [hTS] at hz2
      have hz1' : u' (S z) = vecDot (matVecMul (matTranspose R) ξ) (S z) +
          ZeroTraceSobolev.toL2 (solutionZeroTrace _ (cube_isDomain 0 l) (rigidPull R x a)
            (IsUniformlyElliptic.rigidPull hR hT ha) (matVecMul (matTranspose R) ξ) 0) (S z) := hz1
      linarith
    · have hT0 := (measurePreserving_cubeMotion hR x hT).quasiMeasurePreserving.ae
        (Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volume.restrict (rotCube R x l)))
      filter_upwards [hT0, Lp.coeFn_zero (E := Vec d) (p := 2)
        (μ := volume.restrict (cube (0 : Vec d) l))] with y h1 h2
      rw [h2, rigidPullVec, h1]
      exact (Matrix.mulVec_zero (matTranspose R)).symm

end LagrangianIntermittency.Continuity
