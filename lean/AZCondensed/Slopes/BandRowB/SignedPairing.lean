module

public import AZCondensed.Slopes.BandRowA.Trace
import AZCondensed.Slopes.BandRowB.MatrixReadout
import AZCondensed.Slopes.BandRowB.CellMatrixBounds
import AZCondensed.Prelim.Grid.Partition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Pairing the mean slope with the mean fine observation matrix. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

/-- Frobenius pairing with a fixed matrix, as a continuous linear functional. -/
@[expose] def bandFrobeniusCLM {d : ℕ} (X : Mat d) : Mat d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ ∑ i : Fin d, ∑ j : Fin d, X i j * Y i j
      map_add' := fun Y Z ↦ by
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a Y ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- The matrix pairing is symmetric over the reals. -/
theorem bandFrobeniusCLM_comm {d : ℕ} (X Y : Mat d) :
    bandFrobeniusCLM X Y = bandFrobeniusCLM Y X := by
  change (∑ i, ∑ j, X i j * Y i j) = ∑ i, ∑ j, Y i j * X i j
  simp only [mul_comm]

/-- Pairing with the identity is the trace. -/
theorem bandFrobeniusCLM_one {d : ℕ} (X : Mat d) : bandFrobeniusCLM (1 : Mat d) X = Matrix.trace X := by
  classical
  change (∑ i, ∑ j, (1 : Mat d) i j * X i j) = _
  unfold Matrix.trace
  simp [Matrix.one_apply]

private theorem abs_frobenius_powerRankOne_le {d : ℕ} (X : Mat d) {p : ℝ} (hp : 2 ≤ p) (v : Vec d) :
    |bandFrobeniusCLM X (powerRankOne p v)| ≤ ‖X‖ * vecNorm v ^ p := by
  have he : bandFrobeniusCLM X (powerRankOne p v) =
      vecNorm v ^ (p - 2) * vecDot v (matVecMul X v) := by
    change (∑ i, ∑ j, X i j * powerRankOne p v i j) = _
    simp only [powerRankOne]
    unfold vecDot matVecMul
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      ring
  rw [he, abs_mul, abs_of_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _)]
  calc
    _ ≤ vecNorm v ^ (p - 2) * (matrixOperatorNorm X * vecNormSq v) :=
      mul_le_mul_of_nonneg_left (abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq X v)
        (Real.rpow_nonneg (vecNorm_nonneg _) _)
    _ = _ := by
      rw [matrixOperatorNorm_eq_l2_opNorm, ← vecNorm_sq_eq_vecNormSq, ← Real.rpow_two,
        mul_left_comm, ← Real.rpow_add_of_nonneg (vecNorm_nonneg _) (by linarith) (by norm_num),
        sub_add_cancel]

/-- On a fine cell the Frobenius pairing is bounded by the matrix operator
norm times the trace, because each summand is a nonnegative rank-one matrix. -/
theorem abs_frobenius_observationMatrix_le {d : ℕ} (M : ABKModel d) (n m : ℤ)
    (hm : n + 2 ≤ m) (p : ℝ) (hp : 2 ≤ p) (e' z : Vec d) (obs : Observation d n)
    (ω : ℤ → ShellField d) (X : Mat d) :
    |bandFrobeniusCLM X (observationMatrix M n e' obs p z m ω)| ≤
      ‖X‖ * Matrix.trace (observationMatrix M n e' obs p z m ω) := by
  rw [trace_observationMatrix M n e' obs p hp z m hm]
  let α := cellIndex d n (m - 2)
  have hα : α.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d n (m - 2)).ncard ≠ 0
    rw [Prelim.ncard_cellIndex (by omega : n ≤ m - 2)]; positivity)
  let := hα.fintype
  let v (a : α) := observationVector M n e' obs z m (z + (3 : ℝ) ^ n • fun i ↦ (a.val i : ℝ)) ω
  let c : ℝ := (α.ncard : ℝ)⁻¹
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  unfold observationMatrix latticeAverage
  simp only [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, div_eq_inv_mul]
  change |bandFrobeniusCLM X (c • ∑ a : α, powerRankOne p (v a))| ≤
    ‖X‖ * (c * ∑ a : α, vecNorm (v a) ^ p)
  rw [map_smul, smul_eq_mul, map_sum, abs_mul, abs_of_nonneg hc, mul_left_comm ‖X‖, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
      abs_frobenius_powerRankOne_le X hp (v a))) hc

local instance bandSignedMatrixContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

/-- The expected fine observation matrix has trace given by the origin
observation moment, and obeys the corresponding pairing bound. -/
theorem observationMatrix_mean_pairing_bound {d : ℕ} (M : ABKModel d) (n m : ℤ)
    (hm : n + 2 ≤ m) (p : ℝ) (hp : 2 ≤ p) (e' : Vec d) (obs : Observation d n)
    (hH : Integrable (observationMatrix M n e' obs p 0 m) M.P.toMeasure) :
    let B := ∫ ω, observationMatrix M n e' obs p 0 m ω ∂M.P.toMeasure
    let s := (observationMoment M n e' obs p m 0).toReal
    Matrix.trace B = s ∧ ∀ X : Mat d, |bandFrobeniusCLM X B| ≤ ‖X‖ * s := by
  intro B s
  let H := observationMatrix M n e' obs p 0 m
  let μ := M.P.toMeasure
  let T (ω : ℤ → ShellField d) := Matrix.trace (H ω)
  have htr : ∀ ω, 0 ≤ T ω := by
    intro ω
    have hh := band_lattice_matrix_norm_trace (by omega : n ≤ m - 2) (0 : Vec d) hp
      (fun y ↦ observationVector M n e' obs 0 m y ω)
    simpa only [T, H, observationMatrix_eq_latticeAverage] using (norm_nonneg _).trans hh.1
  have hT : Integrable T μ := by
    have he : T = bandFrobeniusCLM (1 : Mat d) ∘ H :=
      funext fun ω ↦ (bandFrobeniusCLM_one (H ω)).symm
    rw [he]
    exact (bandFrobeniusCLM 1).integrable_comp hH
  have hmean : (∫ ω, T ω ∂μ) = s := by
    have hz : (3 : ℝ) ^ (m - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
      simp only [Pi.zero_apply, Int.cast_zero]
      exact smul_zero _
    have ht : observationMoment M n e' obs p m 0 = ∫⁻ ω, ENNReal.ofReal (T ω) ∂μ := by
      simp only [observationMoment, hz, T, H, trace_observationMatrix M n e' obs p hp 0 m hm, μ]
    dsimp only [s]
    rw [ht, ← ofReal_integral_eq_lintegral_ofReal hT (ae_of_all _ htr),
      ENNReal.toReal_ofReal (integral_nonneg htr)]
  refine ⟨?_, ?_⟩
  · have hh := (bandFrobeniusCLM (1 : Mat d)).integral_comp_comm hH
    simp_rw [bandFrobeniusCLM_one] at hh
    exact hh.symm.trans hmean
  · intro X
    have hh := (bandFrobeniusCLM X).integral_comp_comm hH
    change |bandFrobeniusCLM X (∫ ω, H ω ∂μ)| ≤ _
    rw [← hh]
    calc
      _ ≤ ∫ ω, ‖bandFrobeniusCLM X (H ω)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖X‖ * T ω ∂μ := integral_mono
        ((bandFrobeniusCLM X).integrable_comp hH).norm (hT.const_mul _) (fun ω ↦
          abs_frobenius_observationMatrix_le M n m hm p hp e' 0 obs ω X)
      _ = _ := by rw [integral_const_mul, hmean]

end

end AZCondensed.Slopes
