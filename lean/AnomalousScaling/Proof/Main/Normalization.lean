module

public import AnomalousScaling.Model.Core.Structure
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Frozen.neZero_of_model
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Tactic.FieldSimp

/-! # Homogeneity in the observation direction -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Proof

variable {d : ℕ}

theorem main_vecNorm_pos {v : Vec d} (hv : v ≠ 0) : 0 < Book.Ch02.vecNorm v := by
  apply norm_pos_iff.mpr
  intro h
  exact hv (by simpa using congrArg WithLp.ofLp h)

private theorem main_cellMoment_smul (M : ABKModel d) {n m : ℤ} (hm : n + 2 ≤ m)
    (e v : Vec d) (p : ℝ) (a : ℝ) (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    cellMoment M n e (a • v) p m R ω = |a| ^ p * cellMoment M n e v p m R ω := by
  have := neZero_of_model M
  classical
  let := (finite_cellIndex d n (m - 2)).fintype
  rw [cellMoment_eq_cellMatrix M hm, cellMoment_eq_cellMatrix M hm, ← mul_div_assoc]
  simp only [matVecMul_smul, vecDot_smul_left, abs_mul,
    Real.mul_rpow (abs_nonneg a) (abs_nonneg _), Finset.mul_sum]

private theorem main_normalization_smul (a : ℝ) (v : Vec d) (p : ℝ) :
    normalization (a • v) p = |a| ^ p * normalization v p := by
  rw [normalization, normalization, Algsuperdiff.Section5.Support.vecNorm_smul,
    Real.mul_rpow (abs_nonneg _) (Book.Ch02.vecNorm_nonneg v)]
  ac_rfl

theorem main_structureFunction_smul (M : ABKModel d) {n m : ℤ} (hm : n + 2 ≤ m)
    (e v : Vec d) (p : ℝ) {a : ℝ} (ha : a ≠ 0) :
    structureFunction M n e (a • v) p m = structureFunction M n e v p m := by
  have ha' : 0 < |a| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr ha) _
  simp only [structureFunction, main_normalization_smul, main_cellMoment_smul M hm,
    ENNReal.ofReal_mul ha'.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_assoc, ← ENNReal.ofReal_mul' ha'.le, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ ha'.ne', mul_one]

theorem main_rotStructure_smul (M : ABKModel d) {n m : ℤ} (hm : n + 2 ≤ m)
    (e v : Vec d) (p : ℝ) {a : ℝ} (ha : a ≠ 0)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    rotStructure M n e (a • v) p m R ω = rotStructure M n e v p m R ω := by
  have ha' : 0 < |a| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr ha) _
  rw [rotStructure, rotStructure, main_normalization_smul, main_cellMoment_smul M hm,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ ha'.ne']

end AnomalousScaling.Proof
