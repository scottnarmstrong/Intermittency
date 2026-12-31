module

public import AnomalousScaling.Model.Core.Structure
import AnomalousScaling.Frozen.haar_stationarity
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Measurable
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mean and order comparisons for the sample structure functions -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Proof

variable {d : ℕ}

private theorem main_normalization_nonneg (v : Vec d) (p : ℝ) :
    0 ≤ normalization v p := by
  refine mul_nonneg (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) ?_
  exact Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _

theorem main_normalization_pos_of_structureFunction_pos (M : ABKModel d) (n m : ℤ)
    (e v : Vec d) (p : ℝ) (hS : 0 < structureFunction M n e v p m) :
    0 < normalization v p := by
  have hn := main_normalization_nonneg v p
  by_contra! h
  have hz : normalization v p = 0 := le_antisymm h hn
  simp [structureFunction, hz] at hS

theorem main_lintegral_sampleStructure (M : ABKModel d) (n m : ℤ) (e v : Vec d) (p : ℝ) :
    (∫⁻ ω, sampleStructure M n e v p m ω ∂M.P.toMeasure) =
      structureFunction M n e v p m := by
  have hB := inv_nonneg.mpr (main_normalization_nonneg v p)
  simp only [sampleStructure, rotStructure, structureFunction, ENNReal.ofReal_mul hB,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem main_lintegral_rotStructure_le (M : ABKModel d) (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n m : ℤ} (hm : n + 2 ≤ m)
    (e v : Vec d) (he : Book.Ch02.vecNorm e = 1) (hv : Book.Ch02.vecNorm v = 1)
    {p : ℝ} (hp : 2 ≤ p) (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (∫⁻ ω, ENNReal.ofReal (rotStructure M n e v p m R ω) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (normalization v p)⁻¹ * structureFunction M n e v p m := by
  have := neZero_of_model M
  classical
  let := (finite_cellIndex d n (m - 2)).fintype
  let Q (ω : ℤ → ShellField d) (y : cellIndex d n (m - 2)) :=
    matVecMul (matTranspose (cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simp) ω)) v
  let Y (ω : ℤ → ShellField d) := ENNReal.ofReal
    (cellAvg (cellIndex d n (m - 2)) fun y ↦ Book.Ch02.vecNorm (Q ω y) ^ p)
  have heR : Book.Ch02.vecNorm (matVecMul (matTranspose R.1) e) = 1 :=
    (vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem R.2) e).trans he
  have hpoint (ω : ℤ → ShellField d) :
      ENNReal.ofReal (cellMoment M n e v p m R ω) ≤ Y (envPull R.1 0 ω) := by
    rw [cellMoment_eq_cellMatrix M hm]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Y, cellAvg]
    rw [finsum_eq_sum_of_fintype]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro y _
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith only [hp])
    rw [← mul_one (Book.Ch02.vecNorm (Q (envPull R.1 0 ω) y)), ← heR]
    exact Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm _ _
  have hYm : Measurable Y := by
    apply Measurable.ennreal_ofReal
    dsimp only [Y, cellAvg]
    simp only [finsum_eq_sum_of_fintype]
    refine (Finset.measurable_sum _ fun y _ ↦ ?_).div_const _
    refine (Real.continuous_rpow_const (by linarith only [hp] : 0 ≤ p)).measurable.comp ?_
    have hy : y.1 - 0 ∈ cellIndex d n (m - 2) := by simp
    have hQ (i : Fin d) : Measurable (fun ω ↦ Q ω y i) :=
      Finset.measurable_sum _ fun j _ ↦ (measurable_cellMatrix M.nu_pos hm hy j i).mul_const _
    exact (continuous_norm.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval hQ)))
  have hmap : (∫⁻ ω, Y (envPull R.1 0 ω) ∂M.P.toMeasure) = ∫⁻ ω, Y ω ∂M.P.toMeasure := by
    rw [← lintegral_map hYm (measurable_envPull _ _), map_envPull M hR R.2]
  have hid := (AnomalousScaling.haar_stationarity d hd cstar hcstar γ hγ M hM hR n e v he hv).1 p hp m hm
  simp only [rotStructure, ENNReal.ofReal_mul (inv_nonneg.mpr (main_normalization_nonneg v p)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  rw [hid, ← hmap]
  exact lintegral_mono hpoint

private theorem main_cellMoment_nonneg (M : ABKModel d) {n m : ℤ} (hm : n + 2 ≤ m)
    (e v : Vec d) (p : ℝ) (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    0 ≤ cellMoment M n e v p m R ω := by
  have := neZero_of_model M
  classical
  let := (finite_cellIndex d n (m - 2)).fintype
  rw [cellMoment_eq_cellMatrix M hm]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)

private theorem main_cellMoment_le_one_add (M : ABKModel d) {n m : ℤ} (hm : n + 2 ≤ m)
    (e v : Vec d) {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    cellMoment M n e v p m R ω ≤ 1 + cellMoment M n e v q m R ω := by
  have := neZero_of_model M
  classical
  let := (finite_cellIndex d n (m - 2)).fintype
  rw [cellMoment_eq_cellMatrix M hm, cellMoment_eq_cellMatrix M hm]
  let I := cellIndex d n (m - 2)
  let N := (Nat.card I : ℝ)
  let z (y : I) := |vecDot (matVecMul (matTranspose
    (cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simp) (envPull R.1 0 ω))) v)
      (matVecMul (matTranspose R.1) e)|
  change (∑ y : I, z y ^ p) / N ≤ 1 + (∑ y : I, z y ^ q) / N
  have hN : 0 ≤ N := Nat.cast_nonneg _
  rcases hN.eq_or_lt with h | h
  · simp [← h]
  rw [← div_self h.ne', ← add_div]
  apply div_le_div_of_nonneg_right _ h.le
  have hconst : (∑ _y : I, (1 : ℝ)) = N := by simp [N, Nat.card_eq_fintype_card]
  rw [← hconst, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  by_cases hz : 1 ≤ z y
  · exact (Real.rpow_le_rpow_of_exponent_le hz hpq).trans (le_add_of_nonneg_left zero_le_one)
  · have H := Real.rpow_le_one (abs_nonneg _) (le_of_not_ge hz) (by linarith only [hp])
    exact H.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))

theorem main_rotStructure_order_bound (M : ABKModel d) (n : ℤ) (e v : Vec d) {p q : ℝ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hBq : 0 < normalization v q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℤ, n + 2 ≤ m →
      ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d),
        ENNReal.ofReal (rotStructure M n e v p m R ω) ≤
          ENNReal.ofReal K * (1 + ENNReal.ofReal (rotStructure M n e v q m R ω)) := by
  let B := (normalization v p)⁻¹
  let C := normalization v q
  have hB : 0 ≤ B := inv_nonneg.mpr (main_normalization_nonneg v p)
  let K := max B (B * C)
  have hK : 0 ≤ K := hB.trans (le_max_left _ _)
  refine ⟨K, hK, fun m hm R ω ↦ ?_⟩
  have hq : 0 ≤ rotStructure M n e v q m R ω :=
    mul_nonneg (inv_nonneg.mpr hBq.le) (main_cellMoment_nonneg M hm e v q R ω)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hq, ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ B * (1 + cellMoment M n e v q m R ω) :=
      mul_le_mul_of_nonneg_left (main_cellMoment_le_one_add M hm e v hp hpq R ω) hB
    _ = B + B * C * rotStructure M n e v q m R ω := by
      rw [rotStructure, mul_assoc B C, ← mul_assoc C, mul_inv_cancel₀ hBq.ne', one_mul]
      ring
    _ ≤ K * (1 + rotStructure M n e v q m R ω) := by
      rw [mul_add, mul_one]
      exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)

theorem main_sampleStructure_order_bound (M : ABKModel d) (n : ℤ) (e v : Vec d) {p q : ℝ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hBq : 0 < normalization v q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℤ, n + 2 ≤ m → ∀ ω : ℤ → ShellField d,
      sampleStructure M n e v p m ω ≤
        ENNReal.ofReal K * (1 + sampleStructure M n e v q m ω) := by
  obtain ⟨K, hK, hcomp⟩ := main_rotStructure_order_bound M n e v hp hpq hBq
  have := isProbabilityMeasure_haarO (d := d)
  refine ⟨K, hK, fun m hm ω ↦ ?_⟩
  rw [sampleStructure, sampleStructure]
  calc
    _ ≤ ∫⁻ R, ENNReal.ofReal K * (1 + ENNReal.ofReal (rotStructure M n e v q m R ω)) ∂haarO d :=
      lintegral_mono (fun R ↦ hcomp m hm R ω)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
        lintegral_const, measure_univ, mul_one]

end AnomalousScaling.Proof
