module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.FirstOrder.Mean.Symmetry
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.identDistrib_rotCubeMatrix

/-! # Signed-permutation covariance of the family of cell matrices -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- The averaged observable of the cell family is invariant under conjugation by a signed permutation. -/
theorem columns_signedPerm_lintegral (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hm : n + 2 ≤ m) {S : Mat d} (hS : IsSignedPermutationMatrix S)
    {f : Mat d → ℝ} (hf : Measurable f) :
    haveI := neZero_of_model M
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      f (S.transpose * cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω * S))
        ∂M.P.toMeasure) =
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      f (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω)) ∂M.P.toMeasure := by
  classical
  let := neZero_of_model M
  have hSo : S ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_orthogonalGroup_iff _ _).2 hS.mul_transpose_self
  obtain ⟨T, hT, hpres, _⟩ := FirstOrder.mean_signedPermutation_geometry hS
  let I := cellIndex d n (m - 2)
  let : Fintype I := (finite_cellIndex d n (m - 2)).fintype
  let e : I ≃ I := T.toEquiv.subtypeEquiv fun z ↦ by
    change latticePt n z ∈ openCubeSet (originCube d (m - 2)) ↔
      latticePt n (T z) ∈ openCubeSet (originCube d (m - 2))
    rw [hT]
    simpa only [cube, zero_vadd] using (hpres (m - 2) (latticePt n z)).symm
  let c (y : I) : CubePair d := ⟨((0, m), (latticePt n y, n)), by
    have hs := cell_subset_cube hm (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2)
    change cube (latticePt n y.1) n ⊆ cube (latticePt n 0) m at hs
    rwa [TwoLevel.latticePt_zero] at hs⟩
  let B (y : I) := cellMatrix M.nu_pos hm (z := 0) (z' := y.1)
    (by simpa only [sub_zero] using y.2)
  have hB (y : I) (ω : ℤ → ShellField d) :
      cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω = B y ω := by
    simpa only [TwoLevel.latticePt_zero] using
      (cubeMatrix_eq_cellMatrix M.nu_pos hm (z := 0) (z' := y.1)
        (by simpa only [sub_zero] using y.2) ω)
  have hrot (y : I) (ω : ℤ → ShellField d) :
      rotCubeMatrix M.nu_pos hSo 0 (c y) ω = B (e y) ω := by
    rw [← hB]
    have hV : rotCube S (0 + (0 : Vec d)) m = cube 0 m := by
      rw [zero_add, FirstOrder.mean_rotCube_eq_cube hSo hpres,
        show matVecMul S 0 = 0 from Matrix.mulVec_zero _]
    have hQ : rotCube S (0 + latticePt n y.1) n = cube (latticePt n (e y).1) n := by
      rw [zero_add, FirstOrder.mean_rotCube_eq_cube hSo hpres]
      exact congrArg (fun x ↦ cube x n) (hT n y.1).symm
    let D := {U : Set (Vec d) // IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty}
    let A (U : D) (Q : Set (Vec d)) : Mat d := Matrix.of fun i k ↦
      volumeAverageVec Q (solutionGrad U.1 U.2 (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω U.2.2.1) (Pi.single k 1) 0) i
    let U : D := ⟨rotCube S (0 + (0 : Vec d)) m, rotCube_isDomain hSo _ _⟩
    let V : D := ⟨cube 0 m, cube_isDomain 0 m⟩
    have hUV : U = V := Subtype.ext hV
    change A U (rotCube S (0 + latticePt n y.1) n) =
      A V (cube (latticePt n (e y).1) n)
    exact congrArg₂ A hUV hQ
  let F (A : CubePair d → Mat d) := ENNReal.ofReal (cellAvg I fun y ↦ f (A (c y)))
  have hF : Measurable F := by
    unfold F cellAvg
    simp only [finsum_eq_sum_of_fintype]
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    refine Finset.measurable_sum _ fun y _ ↦ ?_
    exact hf.comp (measurable_pi_apply (c y))
  have hlaw := (identDistrib_rotCubeMatrix d hd cstar hcstar γ M hM hRot S hSo 0).comp hF
  have hrw (ω : ℤ → ShellField d) :
      (F ∘ fun ω (q : CubePair d) ↦ S.transpose * rotCubeMatrix M.nu_pos hSo 0 q ω * S) ω =
        ENNReal.ofReal (cellAvg I fun y ↦ f (S.transpose * B y ω * S)) := by
    change ENNReal.ofReal (cellAvg I fun y ↦
      f (S.transpose * rotCubeMatrix M.nu_pos hSo 0 (c y) ω * S)) = _
    simp only [hrot, cellAvg, finsum_eq_sum_of_fintype]
    rw [e.sum_comp (fun y ↦ f (S.transpose * B y ω * S))]
  calc
    _ = ∫⁻ ω, (F ∘ fun ω (q : CubePair d) ↦
        S.transpose * rotCubeMatrix M.nu_pos hSo 0 q ω * S) ω ∂M.P.toMeasure :=
      lintegral_congr fun ω ↦ (hrw ω).symm
    _ = _ := hlaw.lintegral_eq.trans (lintegral_congr fun ω ↦ by
      change ENNReal.ofReal (cellAvg I fun y ↦
        f (cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω)) = _
      simp only [hB]
      rfl)

end IntermittentField
