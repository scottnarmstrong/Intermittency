module

public import AnomalousScaling.Exports.LagrangianP2Rot
public import SpontaneousStochasticity.Resolvent.MaxPrinciple

/-!
# Rotation of the scalar-forced weak form (*Lagrangian intermittency*, Lemma 7.2, 07:13–21)

If `u ∈ H¹₀(U)` solves `-∇·(a∇u) = F` weakly, then `u ∘ R ∈ H¹₀(R⁻¹U)` solves the same equation
for `Rᵗ a(R·) R` and `F ∘ R` (`R` orthogonal), and conversely; `u` may be any `H¹` function, so that
a boundary datum is allowed.  This is the change of variables behind the sandwich of the cube
resolvents and the rotated Dirichlet problem; the proof tests against the rotations of the test
functions (`H10Function.rotatePull` for `R` and for `Rᵗ`).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- The rotation `x ↦ Rᵗ x` as a continuous map (used to rotate the data of path tests). -/
@[expose] def rotVecMap (R : Mat d) : C(Vec d, Vec d) :=
  ⟨matVecMul (matTranspose R), (Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional⟩

theorem lirotB1_rotatePull_toFun {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) (u : H10Function U) (x : Vec d) :
    (H10Function.rotatePull hR hV u).toH1Function.toFun x = u.toH1Function.toFun (matVecMul R x) := by
  rw [H10Function.rotatePull_toH1Function, H1Function.rotatePull_toFun]

theorem lirotB1_rotatePull_grad {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) (u : H10Function U) (x : Vec d) :
    (H10Function.rotatePull hR hV u).toH1Function.grad x =
      matVecMul (matTranspose R) (u.toH1Function.grad (matVecMul R x)) := by
  rw [H10Function.rotatePull_toH1Function, H1Function.rotatePull_grad]

/-- B1.1: the change of variables for SS's scalar-forced weak form, `V = R⁻¹U`, in both
directions.  `w` is any `H¹` function and `w'` any one with `∇w' = Rᵗ ∇w(R·)`. -/
theorem lirotB1_isScalarForcedWeakSolution_iff {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U)
    (a : CoeffField d) (F : Vec d → ℝ) (w : H1Function U) (w' : H1Function V)
    (hgrad : ∀ x, w'.grad x = matVecMul (matTranspose R) (w.grad (matVecMul R x))) :
    IsScalarForcedWeakSolution (fun x => matTranspose R * a (matVecMul R x) * R) V
        (fun x => F (matVecMul R x)) w' ↔
      IsScalarForcedWeakSolution a U F w := by
  have hU : U = matVecMul (matTranspose R) ⁻¹' V := by
    ext y
    rw [hV, Set.mem_preimage, Set.mem_preimage, matVecMul_matVecMul_transpose hR]
  have hflux (x g : Vec d) : matVecMul (matTranspose R * a (matVecMul R x) * R)
        (matVecMul (matTranspose R) g) =
      matVecMul (matTranspose R) (matVecMul (a (matVecMul R x)) g) := by
    change (matTranspose R * a (matVecMul R x) * R).mulVec ((matTranspose R).mulVec g) =
      (matTranspose R).mulVec ((a (matVecMul R x)).mulVec g)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, orthogonal_mul_transpose hR, Matrix.mul_one,
      Matrix.mulVec_mulVec]
  have hF : MemScalarL2 V (fun x => F (matVecMul R x)) ↔ MemScalarL2 U F := by
    have hemb := (Matrix.mulVecLin R).continuous_of_finiteDimensional.measurableEmbedding
      (Function.LeftInverse.injective (matVecMul_transpose_matVecMul hR))
    have hmp : MeasurePreserving (matVecMul R) (volume.restrict V) (volume.restrict U) := by
      rw [hV]
      exact (measurePreserving_matVecMul_orthogonal hR).restrict_preimage_emb hemb U
    have h := hemb.memLp_map_measure_iff (g := F) (p := 2) (μ := volume.restrict V)
    rw [show Measure.map (Matrix.mulVecLin R) (volume.restrict V) = volume.restrict U from
      hmp.map_eq] at h
    exact h.symm
  refine ⟨fun h => ⟨hF.1 h.1, fun ψ => ?_⟩, fun h => ⟨hF.2 h.1, fun v => ?_⟩⟩
  · have h1 := h.2 (H10Function.rotatePull hR hV ψ)
    simp only [lirotB1_rotatePull_toFun, lirotB1_rotatePull_grad, hgrad, hflux,
      vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR)] at h1
    rw [← setIntegral_comp_matVecMul hR hV, ← setIntegral_comp_matVecMul hR hV]
    exact h1
  · have h1 := h.2 (H10Function.rotatePull (orthogonal_transpose_mem hR) hU v)
    rw [← setIntegral_comp_matVecMul hR hV, ← setIntegral_comp_matVecMul hR hV] at h1
    simp only [lirotB1_rotatePull_toFun, lirotB1_rotatePull_grad,
      matVecMul_transpose_matVecMul hR] at h1
    rw [show matTranspose (matTranspose R) = R from Matrix.transpose_transpose R] at h1
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans h1
    simp only [hgrad, hflux]
    rw [← vecDot_matVecMul_orthogonal hR, matVecMul_matVecMul_transpose hR]

end LagrangianIntermittency.Paths
