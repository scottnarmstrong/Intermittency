module

public import QuenchedIntermittency.Separation.CameronMartin.Shells
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! # The central cell and the structure function

The moment estimate in Proposition 10.3, Step 6
(`08-separation.tex:123`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- The event that the central cell has a large amplitude is measurable. -/
theorem qigrowC_measurableSet_centralCell {d : ℕ} [NeZero d] (M : ABKModel d) {m n : ℤ}
    (hm : n + 2 ≤ m) (a : ℝ) (e : Vec d) :
    MeasurableSet {ω : ℤ → ShellField d |
      a ≤ vecNorm (matVecMul (IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n) ω) e)} := by
  have hz : (0 : Fin d → ℤ) - 0 ∈ cellIndex d n (m - 2) := by
    simpa only [sub_zero] using SecondOrder.so_zero_mem_cellIndex n (m - 2)
  have hB (ω : ℤ → ShellField d) := IntermittentField.cubeMatrix_eq_cellMatrix M.nu_pos hm hz ω
  simp only [TwoLevel.latticePt_zero] at hB
  simp only [hB]
  refine measurableSet_le measurable_const
    (Fresh.Vector.continuous_euclideanVecNorm.measurable.comp ?_)
  have hmat : Measurable (cellMatrix M.nu_pos hm hz) := Measurable.of_eval fun i ↦
    Measurable.of_eval fun j ↦ measurable_cellMatrix M.nu_pos hm _ i j
  change Measurable fun ω ↦ (cellMatrix M.nu_pos hm hz ω).mulVec e
  fun_prop

/-- A lower bound for the structure function in terms of the probability of a central-cell
amplitude: one of the `3^{d(m-n-2)}` cells and one of the `d` directions are kept. -/
theorem qigrowC_structureFn_ge_centralCell {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {cstar γ : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    {M : ABKModel d} (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {m n : ℤ} (hm : n + 2 ≤ m) {p : ℝ} (hp : 2 ≤ p) (e' : Vec d) (he' : vecNorm e' = 1)
    {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal ((d : ℝ) ^ (-p / 2) * (3 : ℝ) ^ (-((d : ℝ) * (m - n - 2))) * a ^ p) *
      M.P.toMeasure {ω : ℤ → ShellField d |
        a ≤ vecNorm (matVecMul (IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n) ω)
          (basisVec 0))} ≤ IntermittentField.structureFn M e' p m n hm := by
  classical
  set A := {ω : ℤ → ShellField d |
    a ≤ vecNorm (matVecMul (IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n) ω) (basisVec 0))}
  have hA : MeasurableSet A := qigrowC_measurableSet_centralCell M hm a (basisVec 0)
  let cells := cellIndex d n (m - 2)
  let : Fintype cells := (finite_cellIndex_of_le (d := d) (by omega : n ≤ m - 2)).fintype
  let z : cells := ⟨0, SecondOrder.so_zero_mem_cellIndex n (m - 2)⟩
  let B (y : cells) := cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simpa only [sub_zero] using y.2)
  let e : Vec d := basisVec 0
  have he : vecNorm e = 1 := by
    apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec, one_pow]
  have hB (ω : ℤ → ShellField d) :
      B z ω = IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n) ω := by
    simpa only [B, z, TwoLevel.latticePt_zero] using
      (IntermittentField.cubeMatrix_eq_cellMatrix M.nu_pos hm (z := 0) (z' := 0)
        (by simpa only [sub_zero] using z.2) ω).symm
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hp0 : 0 ≤ p := by linarith only [hp]
  let w := (3 : ℝ) ^ (-((d : ℝ) * (m - n - 2)))
  have hw : w = (Nat.card cells : ℝ)⁻¹ := by
    rw [Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow (by omega : n ≤ m - 2)]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    have hcast : ((m - 2 - n).toNat : ℝ) = (m : ℝ) - 2 - n := by
      exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ m - 2 - n by omega))
    rw [Nat.cast_mul, hcast]
    dsimp only [w]
    congr 1
    ring
  have hsingle (ω : ℤ → ShellField d) :
      w * vecNorm (matVecMul (B z ω) e) ^ p ≤
        cellAvg cells fun y ↦ vecNorm (matVecMul (B y ω) e) ^ p := by
    rw [hw, cellAvg, finsum_eq_sum_of_fintype, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun y ↦ vecNorm (matVecMul (B y ω) e) ^ p)
        (fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
        (Finset.mem_univ z)) (Nat.cast_nonneg _)
  have hread :
      ENNReal.ofReal (w * a ^ p) * M.P.toMeasure A ≤
        ∫⁻ ω, ENNReal.ofReal (cellAvg cells fun y ↦ vecNorm (matVecMul (B y ω) e) ^ p) ∂M.P.toMeasure := by
    rw [← lintegral_indicator_const hA]
    apply lintegral_mono
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have hv : a ≤ vecNorm (matVecMul (B z ω) e) := by
        rw [hB]
        exact hω
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hv hp0)
        (by dsimp only [w]; positivity)).trans (hsingle ω))
    · rw [Set.indicator_of_notMem hω]
      exact bot_le
  have hdir := (IntermittentField.columns_signedPerm_moment_bounds hd hc M hM hRot hm hp e' he').2.2.1
  have hcol := (IntermittentField.columns_signedPerm_moment_bounds hd hc M hM hRot hm hp e he).2.1
  dsimp only at hdir hcol
  change ENNReal.ofReal ((d : ℝ) ^ (-p / 2) * w * a ^ p) * _ ≤ _
  rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hdpos.le _), mul_assoc]
  exact (mul_le_mul_right (hread.trans hcol) _).trans hdir

end QuenchedIntermittency.Separation
