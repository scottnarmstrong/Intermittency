module

public import SpontaneousStochasticity.Compare.ClipLipschitz
public import SpontaneousStochasticity.Compare.ClassAdmission
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Blocks.LipschitzGauge
import SpontaneousStochasticity.Compare.Radius
import Mathlib.Analysis.Calculus.MeanValue

/-! # Pointwise control of the coefficient difference quotient -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped Matrix.Norms.Elementwise NNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparison_vecNorm_basis (i : Fin d) : vecNorm (basisVec i) = 1 := by
  have hs : vecNorm (basisVec i) ^ 2 = 1 := by
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec]
  have hn : 0 ≤ vecNorm (basisVec i) := norm_nonneg _
  nlinarith only [hs, hn]

private theorem comparison_smul_basis_mem_cube (i : Fin d) {r t : ℝ} (hr : 0 < r)
    (ht : |t| < r / 2) : t • basisVec i ∈ openCube (0 : Vec d) r := by
  intro j _
  change t * basisVec i j ∈ Set.Ioo (0 - r / 2) (0 + r / 2)
  by_cases h : j = i
  · subst j
    simpa only [basisVec, Pi.single_eq_same, mul_one, zero_sub, zero_add, Set.mem_Ioo] using
      abs_lt.mp ht
  · simp [basisVec, Pi.single_eq_of_ne h, hr]

private theorem comparison_entry_difference {f : Vec d → Mat d} (hf : Differentiable ℝ f)
    (i j k : Fin d) {r D δ : ℝ} (hr : 0 < r) (hδ : |δ| < r / 2)
    (hD : ∀ x ∈ openCube (0 : Vec d) r, ShellField.matrixDerivativeNorm (fderiv ℝ f x) ≤ D) :
    |f (δ • basisVec i) j k - f 0 j k| ≤ D * |δ| := by
  let R : Mat d →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.proj j
  let C : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let L : Mat d →L[ℝ] ℝ := C.comp R
  let F (t : ℝ) := L (f (t • basisVec i))
  have hd (t : ℝ) : HasDerivAt F (L (fderiv ℝ f (t • basisVec i) (basisVec i))) t := by
    have hh := (hf (t • basisVec i)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const (basisVec i))
    have hc := L.hasFDerivAt.comp_hasDerivAt t hh
    simp only [one_smul] at hc
    exact hc
  have hnorm (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) δ) : ‖deriv F t‖ ≤ D := by
    have hta : |t| ≤ |δ| := by
      rcases le_total 0 δ with h | h
      · rw [Set.uIcc_of_le h] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h]
        exact ht.2
      · rw [Set.uIcc_of_ge h] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h]
        exact neg_le_neg ht.1
    rw [(hd t).deriv, Real.norm_eq_abs]
    exact (abs_entry_le_matrixOperatorNorm _ j k).trans
      ((ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _
        (comparison_vecNorm_basis i).le).trans (hD _ (comparison_smul_basis_mem_cube i hr (hta.trans_lt hδ))))
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le (f := F)
    (fun t _ => (hd t).differentiableAt) hnorm (convex_uIcc _ _)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hb
  change |L (f (δ • basisVec i)) - L (f ((0 : ℝ) • basisVec i))| ≤ D * |δ| at hb
  rw [zero_smul] at hb
  exact hb

private theorem comparison_block_pointwise_difference {f : Vec d → Mat d}
    (hf : ContDiff ℝ 1 f) (i : Fin d) {ell : ℤ} {δ : ℝ}
    (hδ : |δ| < (3 : ℝ) ^ ell / 2) :
    matrixFrobeniusNorm (f (δ • basisVec i) - f 0) ≤
      (d : ℝ) ^ 2 * ((3 : ℝ) ^ ell)⁻¹ * Blocks.blockDerivativeSize ell 0 f * |δ| := by
  let r := (3 : ℝ) ^ ell
  let U := openCube (0 : Vec d) r
  let D := ⨆ x : U, ShellField.matrixDerivativeNorm (fderiv ℝ f x.1)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hclosed : IsCompact (closure U) := by
    rw [Classical.closure_openCube_eq_supClosedBall _ hr]
    exact isCompact_closedBall _ _
  have hc : Continuous (fun x => ShellField.matrixDerivativeNorm (fderiv ℝ f x)) :=
    ShellField.matrixDerivativeNorm_continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hb : BddAbove (Set.range fun x : U => ShellField.matrixDerivativeNorm (fderiv ℝ f x.1)) := by
    refine ((hclosed.image hc).bddAbove).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, subset_closure x.2, rfl⟩
  have hD (x : Vec d) (hx : x ∈ U) : ShellField.matrixDerivativeNorm (fderiv ℝ f x) ≤ D :=
    le_ciSup hb ⟨x, hx⟩
  have hDle : r * D ≤ Blocks.blockDerivativeSize ell 0 f := by
    unfold Blocks.blockDerivativeSize
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Real.iSup_nonneg fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _))
  have hDe : D ≤ r⁻¹ * Blocks.blockDerivativeSize ell 0 f := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hr).2 (by simpa only [mul_comm] using hDle)
  calc
    _ ≤ ∑ j : Fin d, ∑ k : Fin d, |(f (δ • basisVec i) - f 0) j k| :=
      matrixFrobeniusNorm_le_sum_abs_entries _
    _ ≤ ∑ _j : Fin d, ∑ _k : Fin d, D * |δ| := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        comparison_entry_difference (hf.differentiable one_ne_zero) i j k hr hδ hD
    _ = (d : ℝ) ^ 2 * D * |δ| := by simp; ring
    _ ≤ _ := by
      rw [mul_assoc ((d : ℝ) ^ 2) ((3 : ℝ) ^ ell)⁻¹]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDe (sq_nonneg _)) (abs_nonneg _)

open scoped Matrix.Norms.Frobenius in
private theorem comparisonClip_frobenius_difference {psi : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (A B : Mat d) :
    matrixFrobeniusNorm (comparisonClip psi rho A - comparisonClip psi rho B) ≤
      (1 + (L : ℝ)) * matrixFrobeniusNorm (A - B) := by
  simp only [matrixFrobeniusNorm_eq_matNorm, matNorm_eq_norm]
  exact (comparisonClip_lipschitzWith hrho hL hpsi hzero).norm_sub_le A B

/-- On a coordinate increment inside the cube of scale ell the clipped
matrix difference is controlled by the original block's derivative gauge. -/
theorem clippedUpperBlock_difference_le (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 ell : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (j : ShellSequence d) (i : Fin d) {δ : ℝ} (hδ : |δ| < (3 : ℝ) ^ ell / 2) :
    matrixFrobeniusNorm
      (clippedUpperBlock P hP nu m h h0 hd psi j (δ • basisVec i) -
        clippedUpperBlock P hP nu m h h0 hd psi j 0) ≤
      (1 + (L : ℝ)) * ((d : ℝ) ^ 2 * ((3 : ℝ) ^ ell)⁻¹ *
        Blocks.blockDerivativeSize ell 0 (Blocks.normalizedUpperBlock P hP nu m h h0 j) * |δ|) := by
  let f := Blocks.normalizedUpperBlock P hP nu m h h0 j
  have hf : ContDiff ℝ 1 f := by
    unfold f
    rw [Blocks.normalizedUpperBlock_eq_shellField]
    exact ShellField.contDiff_two _ |>.of_le (by norm_num)
  exact (comparisonClip_frobenius_difference (comparisonRadius_pos_of_dimension hd) hL hpsi hzero
    (f (δ • basisVec i)) (f 0)).trans
    (mul_le_mul_of_nonneg_left (comparison_block_pointwise_difference hf i hδ) (by positivity))

end SpontaneousStochasticity.Compare
