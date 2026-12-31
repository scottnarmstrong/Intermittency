module

public import AZCondensed.Frozen.Defs.sampleStructure
public import AZCondensed.Frozen.Defs.structureFunction
import AZCondensed.Model.Measurability.CellMoment
import AZCondensed.Frozen.neZero_of_model
import AZCondensed.Prelim.Haar.SphereLaw
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section4.Provider.Annular.LatticeCover
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Integral.Prod

/-! # Sample cell moments and comparison of exponents

Adapted from `AnomalousScaling/Proof/Main/Observations.lean`. The normalized comparison uses the
norm of the observation direction explicitly.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal Pointwise BigOperators

namespace AZCondensed.AsUpper

variable {d : ℕ}

noncomputable section

/-- The maximum of the two sample structures in (9.19). -/
@[expose] def maxSampleStructure (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  max (sampleStructure M n e e' p m ω) (ENNReal.ofReal (rotStructure M n e e' p m R ω))

theorem asUpper_normalization_pos (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {e' : Vec d} (he' : e' ≠ 0) : 0 < normalization e' p := by
  have hn : 0 < vecNorm e' := by
    unfold vecNorm
    exact norm_pos_iff.mpr (by simpa using he')
  exact mul_pos (kappa_pos_le_one hd hp).1 (Real.rpow_pos_of_pos hn _)

theorem asUpper_sample_measurable (M : ABKModel d) (n m : ℤ) (hm : n + 2 ≤ m)
    (e e' : Vec d) {p : ℝ} (hp : 1 ≤ p) :
    Measurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      rotStructure M n e e' p m t.2 t.1) ∧
    Measurable (sampleStructure M n e e' p m) := by
  have h := (Model.measurable_cellMoment M n m e e' hm hp).const_mul (normalization e' p)⁻¹
  have := isProbabilityMeasure_haarO (d := d)
  exact ⟨h, h.ennreal_ofReal.lintegral_prod_right'⟩

theorem asUpper_rot_nonneg (M : ABKModel d) (hd : 2 ≤ d) (n m : ℤ) (e e' : Vec d)
    (he' : e' ≠ 0) {p : ℝ} (hp : 1 ≤ p) (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (ω : ℤ → ShellField d) : 0 ≤ rotStructure M n e e' p m R ω := by
  apply mul_nonneg (inv_nonneg.mpr (asUpper_normalization_pos hd hp he').le)
  unfold cellMoment
  exact div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)

theorem asUpper_lintegral_sampleStructure (M : ABKModel d) (hd : 2 ≤ d)
    (n m : ℤ) (e e' : Vec d) (he' : e' ≠ 0) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, sampleStructure M n e e' p m ω ∂M.P.toMeasure) =
      structureFunction M n e e' p m := by
  have hB := inv_nonneg.mpr (asUpper_normalization_pos hd hp he').le
  simp only [sampleStructure, rotStructure, structureFunction, ENNReal.ofReal_mul hB,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem asUpper_rot_compare (M : ABKModel d) (hd : 2 ≤ d)
    (n m : ℤ) (hm : n + 2 ≤ m) (e e' : Vec d) (he' : e' ≠ 0)
    {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    ENNReal.ofReal (rotStructure M n e e' p m R ω) ≤
      ENNReal.ofReal (kappa d p)⁻¹ * (1 + ENNReal.ofReal (kappa d q) *
        ENNReal.ofReal (rotStructure M n e e' q m R ω)) := by
  have hp1 : 1 ≤ p := by linarith
  have hq1 := hp1.trans hpq
  have hkp := (kappa_pos_le_one hd hp1).1
  have hkq := (kappa_pos_le_one hd hq1).1
  have hn : 0 < vecNorm e' := by
    unfold vecNorm
    exact norm_pos_iff.mpr (by simpa using he')
  have := neZero_of_model M
  classical
  let I := latticeCubeFinset d n (m - 2)
  have hI : cellIndex d n (m - 2) = (I : Set (Fin d → ℤ)) := by
    ext z
    exact (mem_latticeCubeFinset_iff (by omega : n ≤ m - 2) z).symm
  let t (z : Fin d → ℤ) := |vecDot (matVecMul R.1 e')
      (volumeAverageVec (rotCube R.1 ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n)
        (solutionGrad (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2) e 0))| / vecNorm e'
  have ht (z) : 0 ≤ t z := div_nonneg (abs_nonneg _) hn.le
  have heq (r : ℝ) :
      rotStructure M n e e' r m R ω =
        (kappa d r)⁻¹ * ((∑ z ∈ I, t z ^ r) / I.card) := by
    unfold rotStructure normalization cellMoment
    rw [hI, Set.ncard_coe_finset, finsum_mem_coe_finset]
    dsimp only [t]
    simp_rw [Real.div_rpow (abs_nonneg _) hn.le, Finset.sum_div]
    simp only [div_eq_mul_inv, mul_inv_rev, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hsum : (∑ z ∈ I, t z ^ p) / I.card ≤ 1 + (∑ z ∈ I, t z ^ q) / I.card := by
    rcases (Nat.cast_nonneg (α := ℝ) I.card).eq_or_lt with h | h
    · simp [← h]
    rw [← div_self h.ne', ← add_div]
    apply div_le_div_of_nonneg_right _ h.le
    rw [← show (∑ _z ∈ I, (1 : ℝ)) = I.card by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : 1 ≤ t z
    · exact (Real.rpow_le_rpow_of_exponent_le hz hpq).trans (le_add_of_nonneg_left zero_le_one)
    · exact (Real.rpow_le_one (ht _) (le_of_not_ge hz) (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (ht _) _))
  have hrot := asUpper_rot_nonneg M hd n m e e' he' hq1 R ω
  rw [← ENNReal.ofReal_mul hkq.le,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hkq.le hrot),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hkp.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [heq p, heq q, ← mul_assoc, mul_inv_cancel₀ hkq.ne', one_mul]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hkp.le)

/-- Corollary 9.4 (interpolate). The normalized sample maxima at two exponents obey the comparison. -/
theorem maxSampleStructure_le_of_le_exponent (M : ABKModel d) (hd : 2 ≤ d)
    (n m : ℤ) (hm : n + 2 ≤ m) (e e' : Vec d) (he' : e' ≠ 0)
    {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    maxSampleStructure M n e e' p m R ω ≤
      ENNReal.ofReal (kappa d p)⁻¹ * (1 + ENNReal.ofReal (kappa d q) *
        maxSampleStructure M n e e' q m R ω) ∧
    ENNReal.ofReal (kappa d p)⁻¹ * (1 + ENNReal.ofReal (kappa d q) *
        maxSampleStructure M n e e' q m R ω) ≤
      (2 / ENNReal.ofReal (kappa d p)) * max 1 (maxSampleStructure M n e e' q m R ω) := by
  have hkq := (kappa_pos_le_one hd ((by linarith : 1 ≤ p).trans hpq)).2
  have hmeas := (asUpper_sample_measurable M n m hm e e' ((by linarith : 1 ≤ p).trans hpq)).1
  have hmeasR : Measurable (fun R' ↦ ENNReal.ofReal (rotStructure M n e e' q m R' ω)) :=
    (hmeas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have := isProbabilityMeasure_haarO (d := d)
  have hkp := (kappa_pos_le_one hd (by linarith : 1 ≤ p)).1
  have H := asUpper_rot_compare M hd n m hm e e' he' hp hpq
  have hs : sampleStructure M n e e' p m ω ≤
      ENNReal.ofReal (kappa d p)⁻¹ * (1 + ENNReal.ofReal (kappa d q) *
        sampleStructure M n e e' q m ω) := by
    unfold sampleStructure
    refine (lintegral_mono fun R' ↦ H R' ω).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hmeasR]
  constructor
  · apply max_le
    · exact hs.trans (by gcongr; exact le_max_left _ _)
    · exact (H R ω).trans (by gcongr; exact le_max_right _ _)
  · let Z := maxSampleStructure M n e e' q m R ω
    change _ ≤ (2 / ENNReal.ofReal (kappa d p)) * max 1 Z
    rw [div_eq_mul_inv, mul_comm 2, mul_assoc, ← ENNReal.ofReal_inv_of_pos hkp]
    apply mul_le_mul' le_rfl
    calc
      1 + ENNReal.ofReal (kappa d q) * Z ≤ max 1 Z + 1 * max 1 Z := by
        gcongr
        · exact le_max_left _ _
        · exact ENNReal.ofReal_le_one.mpr hkq
        · exact le_max_right _ _
      _ = 2 * max 1 Z := by simp [two_mul]

end
end AZCondensed.AsUpper
