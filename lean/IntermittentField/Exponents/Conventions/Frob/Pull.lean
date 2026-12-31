module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Exponents.Conventions.Frob.Equiv
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Genealogy.Descent.Average

/-!
# The structure function is invariant under signed permutations of `e'` (08:27-28)

`𝒮_p[R e'] = 𝒮_p[e']` for `R` a signed permutation matrix: `ω ↦ ω^{R,0}` preserves the law, and by
`exconv_cellMatrix_signedPerm` it conjugates the cell matrices and permutes the cells.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The expected-cell-average integrand is measurable. -/
theorem exconv_measurable_cellAvg (M : ABKModel d) {m n : ℤ} (hl : n + 2 ≤ m) {f : Mat d → ℝ}
    (hf : Measurable f) :
    haveI := neZero_of_model M
    Measurable fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      f (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) := by
  have := neZero_of_model M
  have hfin : (cellIndex d n (m - 2)).Finite := finite_cellIndex d n (m - 2)
  have := hfin.to_subtype
  have := Fintype.ofFinite (cellIndex d n (m - 2))
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  exact ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun y _ ↦
    hf.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
      measurable_cellMatrix M.nu_pos hl _ i j)).div_const _)

/-- The expected cell average of a nonnegative measurable function of the cell matrices of `□_m`
is unchanged when each matrix `𝔹` is replaced by `Rᵗ 𝔹 R`, `R` a signed permutation matrix. -/
theorem exconv_lintegral_cellAvg_conj (M : ABKModel d) (hrot : IsRotationInvariant M) {R : Mat d}
    (hR : IsSignedPermutationMatrix R) {m n : ℤ} (hl : n + 2 ≤ m) {f : Mat d → ℝ}
    (hf : Measurable f) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        f (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) ∂M.P.toMeasure =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        f (R.transpose * cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω * R))
        ∂M.P.toMeasure := by
  have := neZero_of_model M
  have hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    exact hR.mul_transpose_self
  obtain ⟨T, hTS, hT⟩ := exconv_cellMatrix_signedPerm M.nu_pos hl (n := n) hR
  set S := cellIndex d n (m - 2) with hS
  have hfin : S.Finite := finite_cellIndex d n (m - 2)
  have := hfin.to_subtype
  have := Fintype.ofFinite S
  have hF := exconv_measurable_cellAvg M hl hf
  let e : S ≃ S := T.toEquiv.subtypeEquiv fun a ↦ (hTS a).symm
  have hRR : R.transpose * R = 1 := hR.transpose_mul_self
  have hpt : ∀ ω : ℤ → ShellField d, (cellAvg S fun y ↦ f (cellMatrix M.nu_pos hl (z := 0)
      (z' := y) (by simp) (envPull R 0 ω))) = cellAvg S fun y ↦ f (R.transpose *
        cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω * R) := fun ω ↦ by
    unfold cellAvg
    congr 1
    symm
    rw [← finsum_comp_equiv e]
    refine finsum_congr fun y ↦ ?_
    have h := hT y.1 (by simp) (by simpa using (hTS y.1).2 y.2) ω
    have h2 : cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) (envPull R 0 ω) =
        R.transpose * cellMatrix M.nu_pos hl (z := 0) (z' := T y.1) (by simpa using (hTS y.1).2 y.2) ω * R := by
      rw [h]
      calc _ = (R.transpose * R) * cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp)
            (envPull R 0 ω) * (R.transpose * R) := by rw [hRR, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    exact congrArg f h2.symm
  have h3 := lintegral_map (μ := M.P.toMeasure) hF (measurable_envPull (d := d) R 0)
  rw [map_envPull M hrot hRo 0] at h3
  rw [h3]
  exact lintegral_congr fun ω ↦ by rw [hpt ω]

/-- `𝒮_p[R e'] = 𝒮_p[e']` for a signed permutation matrix `R` (the pullback AZ Lemma 5.1(b)). -/
theorem exconv_structureFn_signedPerm (M : ABKModel d) (hrot : IsRotationInvariant M) {R : Mat d}
    (hR : IsSignedPermutationMatrix R) (e' : Vec d) (p : ℝ) {m n : ℤ} (hl : n + 2 ≤ m) :
    structureFn M (matVecMul R e') p m n hl = structureFn M e' p m n hl := by
  have hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    exact hR.mul_transpose_self
  have h := exconv_lintegral_cellAvg_conj M hrot hR hl
    ((gndesc_continuous_vecNorm_transpose e').measurable.pow_const p)
  unfold structureFn
  rw [h]
  refine lintegral_congr fun ω ↦ ?_
  congr 2
  funext y
  congr 1
  rw [← vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hRo)]
  congr 1
  simp only [matTranspose, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  change Matrix.mulVec _ (Matrix.mulVec _ (Matrix.mulVec _ e')) = Matrix.mulVec _ e'
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end IntermittentField
