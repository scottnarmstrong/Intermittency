module

public import IntermittentField.Propagation.Semigroup.Basic
import IntermittentField.Propagation.Semigroup.Norm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Calculus.MeanValue

/-! # Test functions of one matrix (Lemma 10.9)

Source: `sections/10b-heights.tex:86-98`. The norm `‖f‖*` of *The intermittent field*, (7.3), for
one slot and one copy, the Lipschitz bound for the Frobenius norm, and the effect of a scalar factor
close to one. -/

public section

open Homogenization IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- The norm `‖f‖*` of *The intermittent field*, (7.3), of a function of one matrix (one slot, one
copy): `max_{l ≤ 4} sup_A (1 + |A|_F)^l |D^l f(A)|`, with the Frobenius norm on the directions. -/
@[expose] noncomputable def testNorm (f : Mat d → ℝ) : ℝ≥0∞ :=
  pgsemiNorm fun W : Fin 1 → Fin 1 → Mat d ↦ f (W 0 0)

theorem contDiff_lift {f : Mat d → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 4 fun W : Fin 1 → Fin 1 → Mat d ↦ f (W 0 0) :=
  hf.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Mat d) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → Mat d) 0)).contDiff

theorem pgsemiFrob_const (A : Mat d) : pgsemiFrob (fun (_ : Fin 1) (_ : Fin 1) ↦ A) =
    MatrixChaos.frobNorm A := by
  simp [pgsemiFrob, Real.sqrt_sq (MatrixChaos.frobNorm_nonneg A)]

theorem abs_le_testNorm {f : Mat d → ℝ} (hf : testNorm f ≠ ∞) (A : Mat d)
    : |f A| ≤ (testNorm f).toReal :=
  pgsemi_abs_le_norm hf fun _ _ ↦ A

/-- The first derivative along a segment. -/
private theorem abs_sub_le_of_segment {f : Mat d → ℝ} (hf : ContDiff ℝ 4 f) (hn : testNorm f ≠ ∞)
    (A V : Mat d) {c : ℝ}
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, MatrixChaos.frobNorm V ≤
      c * (1 + MatrixChaos.frobNorm (A + t • V))) :
    |f (A + V) - f A| ≤ c * (testNorm f).toReal := by
  set F : (Fin 1 → Fin 1 → Mat d) → ℝ := fun W ↦ f (W 0 0)
  let L (B : Mat d) : Fin 1 → Fin 1 → Mat d := fun _ _ ↦ B
  have hF : Differentiable ℝ F := (contDiff_lift hf).differentiable (by norm_num)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ F (L A + t • L V))
    (fderiv ℝ F (L A + t • L V) (L V)) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ L A + t • L V) (L V) t := by
      have := ((hasDerivAt_id t).smul_const (L V)).const_add (L A)
      rw [one_smul] at this
      exact this
    exact (hF _).hasFDerivAt.comp_hasDerivAt t h1
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ ↦ F (L A + t • L V))
    (C := c * (testNorm f).toReal) (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ ?_
  · simpa [F, L] using h
  · have h1 := pgsemi_weighted_eval_le (f := F) hn (l := 1) (by norm_num)
      (L A + t • L V) fun _ ↦ L V
    have e : pgsemiFrob (L A + t • L V) = MatrixChaos.frobNorm (A + t • V) :=
      pgsemiFrob_const (A + t • V)
    rw [iteratedFDeriv_one_apply, pow_one, e, Fin.prod_univ_one, pgsemiFrob_const] at h1
    have h2 := hc t (Set.Ico_subset_Icc_self ht)
    have h3 : 0 < 1 + MatrixChaos.frobNorm (A + t • V) := by
      linarith [MatrixChaos.frobNorm_nonneg (A + t • V)]
    rw [Real.norm_eq_abs]
    refine le_of_mul_le_mul_left (h1.trans ?_) h3
    calc _ ≤ (testNorm f).toReal * (c * (1 + MatrixChaos.frobNorm (A + t • V))) :=
          mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
      _ = _ := by ring

/-- `f` is Lipschitz for the Frobenius norm with the constant `‖f‖*`. -/
theorem abs_sub_le_testNorm {f : Mat d → ℝ} (hf : ContDiff ℝ 4 f) (hn : testNorm f ≠ ∞)
    (A B : Mat d) :
    |f A - f B| ≤ (testNorm f).toReal * MatrixChaos.frobNorm (A - B) := by
  have h := abs_sub_le_of_segment hf hn B (A - B) (c := MatrixChaos.frobNorm (A - B)) fun t _ ↦ by
    nlinarith [MatrixChaos.frobNorm_nonneg (A - B), MatrixChaos.frobNorm_nonneg (B + t • (A - B))]
  rwa [add_sub_cancel, mul_comm] at h

/-- A scalar factor `b⁻¹` with `b` close to one changes `f` by at most `2 |b - 1| ‖f‖*`, at every
matrix. -/
theorem abs_inv_smul_sub_le {f : Mat d → ℝ} (hf : ContDiff ℝ 4 f) (hn : testNorm f ≠ ∞) {b : ℝ}
    (hb : 3 / 4 ≤ b)
    (hb' : b ≤ 5 / 4) (A : Mat d) : |f (b⁻¹ • A) - f A| ≤ 2 * |b - 1| * (testNorm f).toReal := by
  have hb0 : 0 < b := by linarith
  have hi : 4 / 5 ≤ b⁻¹ := by rw [le_inv_comm₀ (by norm_num) hb0]; linarith
  have e : |b⁻¹ - 1| ≤ 4 / 3 * |b - 1| := by
    have : b⁻¹ - 1 = b⁻¹ * -(b - 1) := by field_simp; ring
    have h2 : b⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ hb0 (by norm_num)]; linarith
    rw [this, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hb0)]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h := abs_sub_le_of_segment hf hn A ((b⁻¹ - 1) • A) (c := 2 * |b - 1|) fun t ht ↦ by
    have h1 : 4 / 5 ≤ 1 + t * (b⁻¹ - 1) := by nlinarith [ht.1, ht.2]
    have h2 : A + t • (b⁻¹ - 1) • A = (1 + t * (b⁻¹ - 1)) • A := by
      rw [add_smul, one_smul, smul_smul]
    rw [h2, MatrixChaos.frobNorm_smul_eq, MatrixChaos.frobNorm_smul_eq,
      abs_of_pos (by linarith : 0 < 1 + t * (b⁻¹ - 1))]
    have hA := MatrixChaos.frobNorm_nonneg A
    have h3 := mul_le_mul_of_nonneg_right e hA
    have h4 := mul_le_mul_of_nonneg_right h1 hA
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (b - 1))
    nlinarith [abs_nonneg (b - 1), mul_nonneg (abs_nonneg (b - 1)) hA]
  rwa [show A + (b⁻¹ - 1) • A = b⁻¹ • A by rw [sub_smul, one_smul, add_sub_cancel]] at h

end ScalarMultifractal.Typical.Fluctuations
