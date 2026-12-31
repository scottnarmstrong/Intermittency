module

public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.latticePt
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Crossover.Columns.Symmetry
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import AnomalousScaling.FirstOrder.Mean.Symmetry
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import Mathlib.Analysis.Matrix.Normed

/-! The forward second moment agrees with the transpose second moment by signed-permutation symmetry. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

/-- At order two the forward column moment is exactly the transpose structure function. -/
theorem equi_forward_second_moment {d : ℕ} (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n m : ℤ} (hm : n + 2 ≤ m) (e : Vec d) (he : vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) e) ^ 2)
        ∂M.P.toMeasure) = structureFn M e 2 m n hm := by
  classical
  let := neZero_of_model M
  let : Finite (Signed d) := columns_signed_finite
  let : Fintype (Signed d) := Fintype.ofFinite _
  let : Nonempty (Signed d) :=
    ⟨⟨signFlipMatrix ⟨0, by omega⟩, isSignedPermutationMatrix_signFlipMatrix _⟩⟩
  let I := cellIndex d n (m - 2)
  let : Fintype I := (finite_cellIndex d _ _).fintype
  let B (y : I) := cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simp)
  let J (f : Mat d → ℝ) :=
    ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f (B y ω)) ∂M.P.toMeasure
  let T (tr : Bool) (A : Mat d) := if tr then A.transpose else A
  let f (tr : Bool) (x : Vec d) (A : Mat d) := vecNormSq ((T tr A).mulVec x)
  have hB (y : I) : Measurable (B y) := Measurable.of_eval fun i ↦
    Measurable.of_eval fun j ↦ measurable_cellMatrix M.nu_pos hm _ i j
  have hf (tr : Bool) (x : Vec d) : Measurable (f tr x) := by
    unfold f
    simp only [← vecNorm_sq_eq_vecNormSq]
    apply Measurable.pow_const
    refine Fresh.Vector.continuous_euclideanVecNorm.measurable.comp ?_
    cases tr <;> simp only [T, Bool.false_eq_true, reduceIte, ite_true] <;> fun_prop
  have hinv (tr : Bool) (S : Signed d) : J (f tr (S.1.mulVec e)) = J (f tr e) := by
    have hconj (A : Mat d) : f tr e (S.1.transpose * A * S.1) = f tr (S.1.mulVec e) A := by
      have hmat : T tr (S.1.transpose * A * S.1) = S.1.transpose * T tr A * S.1 := by
        cases tr <;> simp [T, Matrix.transpose_mul, Matrix.mul_assoc]
      have horth : S.1 ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
        (Matrix.mem_orthogonalGroup_iff _ _).2 S.2.mul_transpose_self
      simp only [f, hmat, ← Matrix.mulVec_mulVec, ← vecNorm_sq_eq_vecNormSq]
      exact congrArg (· ^ 2) (vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem horth) _)
    have h := columns_signedPerm_lintegral hd hcstar M hM hRot hm S.2 (hf tr e)
    simp_rw [hconj] at h
    exact h
  have hsum (tr : Bool) :
      J (fun A ↦ ∑ S : Signed d, f tr (S.1.mulVec e) A) =
        (Fintype.card (Signed d) : ℝ≥0∞) * J (f tr e) := by
    have hmerge (ω : ℤ → ShellField d) :
        ENNReal.ofReal (cellAvg I fun y ↦ ∑ S : Signed d, f tr (S.1.mulVec e) (B y ω)) =
          ∑ S : Signed d, ENNReal.ofReal (cellAvg I fun y ↦ f tr (S.1.mulVec e) (B y ω)) := by
      simp only [cellAvg, finsum_eq_sum_of_fintype]
      rw [Finset.sum_comm, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
      exact fun _ _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _) (Nat.cast_nonneg _)
    change (∫⁻ ω, _ ∂M.P.toMeasure) = _
    simp_rw [hmerge]
    rw [lintegral_finsetSum _ (fun S _ ↦ Measurable.ennreal_ofReal (by
      simp only [cellAvg, finsum_eq_sum_of_fintype]
      exact (Finset.measurable_sum _ fun y _ ↦ (hf tr (S.1.mulVec e)).comp (hB y)).div_const _))]
    change (∑ S : Signed d, J (f tr (S.1.mulVec e))) = _
    simp only [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have horbit (A : Mat d) :
      (∑ S : Signed d, f false (S.1.mulVec e) A) = ∑ S : Signed d, f true (S.1.mulVec e) A := by
    let := Matrix.frobeniusNormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)
    have hsq (C : Mat d) : ‖C‖ ^ 2 = matrixFrobeniusNormSq C := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, matrixFrobeniusNormSq]
    change (∑ S : Signed d, vecNormSq (A.mulVec (S.1.mulVec e))) =
      ∑ S : Signed d, vecNormSq (A.transpose.mulVec (S.1.mulVec e))
    rw [columns_orbit_sq A e he, columns_orbit_sq A.transpose e he,
      ← hsq A, ← hsq A.transpose, Matrix.frobenius_norm_transpose]
  have h := (hsum false).symm.trans ((congrArg J (funext horbit)).trans (hsum true))
  have hc : (Fintype.card (Signed d) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos.ne' : Fintype.card (Signed d) ≠ 0)
  have heq : J (f false e) = J (f true e) := by
    have hh := congrArg (fun x : ℝ≥0∞ ↦ (Fintype.card (Signed d) : ℝ≥0∞)⁻¹ * x) h
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_mul] using hh
  have hcell (y : I) (ω : ℤ → ShellField d) :
      cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω = B y ω := by
    simpa only [TwoLevel.latticePt_zero] using
      (cubeMatrix_eq_cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simp) ω)
  simpa only [structureFn, J, f, T, Bool.false_eq_true, reduceIte, ite_true, hcell,
    ← vecNorm_sq_eq_vecNormSq, Real.rpow_two, matTranspose, B, I] using! heq

end IntermittentField
