module

public import AnomalousScaling.Prelim.Defs.Rotation
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-! # The pointwise clip of a matrix field

The shot noise is unbounded. We cut it off with `clip H = H / max(1, |H|_F)`, which is continuous
and odd, commutes with conjugation by orthogonal matrices, and does not change the matrices of
Frobenius norm at most one. The clip acts on the skew part of the field. -/

public section

open Homogenization Homogenization.Book.Ch02

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The skew part `(A - Aᵗ)/2`. -/
@[expose] noncomputable def skewPart (A : Mat d) : Mat d := fun a b ↦ (A a b - A b a) / 2

theorem skewPart_skew (A : Mat d) (a b : Fin d) : skewPart A a b = -skewPart A b a := by
  simp only [skewPart]
  ring

theorem skewPart_eq_self {A : Mat d} (hA : ∀ a b, A a b = -A b a) : skewPart A = A := by
  funext a b
  simp only [skewPart, hA b a]
  ring

@[simp] theorem skewPart_zero : skewPart (0 : Mat d) = 0 := by
  funext a b
  simp [skewPart]

theorem skewPart_neg (A : Mat d) : skewPart (-A) = -skewPart A := by
  funext a b
  simp only [skewPart, Matrix.neg_apply]
  ring

theorem skewPart_conj (R A : Mat d) :
    skewPart (R * A * matTranspose R) = R * skewPart A * matTranspose R := by
  have h (B : Mat d) : skewPart B = (1 / 2 : ℝ) • (B - B.transpose) := by
    funext a b
    simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [h, h, matTranspose, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc R A.transpose]

theorem continuous_skewPart : Continuous (skewPart : Mat d → Mat d) := by
  unfold skewPart
  fun_prop

theorem continuous_matrixFrobeniusNorm : Continuous (matrixFrobeniusNorm : Mat d → ℝ) := by
  unfold matrixFrobeniusNorm matrixFrobeniusNormSq
  fun_prop

theorem abs_entry_le_matrixFrobeniusNorm (A : Mat d) (a b : Fin d) :
    |A a b| ≤ matrixFrobeniusNorm A :=
  (abs_entry_le_matrixOperatorNorm A a b).trans (matrixOperatorNorm_le_matrixFrobeniusNorm A)

theorem matrixFrobeniusNorm_smul (c : ℝ) (A : Mat d) :
    matrixFrobeniusNorm (c • A) = |c| * matrixFrobeniusNorm A := by
  have h : matrixFrobeniusNormSq (c • A) = c ^ 2 * matrixFrobeniusNormSq A := by
    simp only [matrixFrobeniusNormSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [matrixFrobeniusNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, matrixFrobeniusNorm]

private theorem matrixFrobeniusNormSq_eq_trace (A : Mat d) :
    matrixFrobeniusNormSq A = (A.transpose * A).trace := by
  simp only [matrixFrobeniusNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

theorem matrixFrobeniusNorm_conj {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (A : Mat d) : matrixFrobeniusNorm (R * A * matTranspose R) = matrixFrobeniusNorm A := by
  have h1 : R.transpose * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR
  have h : (R * A * R.transpose).transpose * (R * A * R.transpose) =
      R * (A.transpose * A) * R.transpose := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R.transpose R, h1, Matrix.one_mul]
  rw [matrixFrobeniusNorm, matrixFrobeniusNorm, matrixFrobeniusNormSq_eq_trace,
    matrixFrobeniusNormSq_eq_trace, matTranspose, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1,
    Matrix.one_mul]

/-- The clip `H / max(1, |H|_F)`. -/
@[expose] noncomputable def clip (H : Mat d) : Mat d := (max 1 (matrixFrobeniusNorm H))⁻¹ • H

private theorem max_pos (H : Mat d) : 0 < max 1 (matrixFrobeniusNorm H) :=
  lt_max_of_lt_left one_pos

theorem continuous_clip : Continuous (clip : Mat d → Mat d) :=
  ((continuous_const.max continuous_matrixFrobeniusNorm).inv₀ fun H ↦ (max_pos H).ne').smul
    continuous_id

theorem matrixFrobeniusNorm_clip_le (H : Mat d) : matrixFrobeniusNorm (clip H) ≤ 1 := by
  rw [clip, matrixFrobeniusNorm_smul, abs_of_pos (inv_pos.2 (max_pos H)),
    inv_mul_le_one₀ (max_pos H)]
  exact le_max_right _ _

theorem abs_clip_le (H : Mat d) (a b : Fin d) : |clip H a b| ≤ 1 :=
  (abs_entry_le_matrixFrobeniusNorm _ a b).trans (matrixFrobeniusNorm_clip_le H)

theorem clip_eq_self {H : Mat d} (hH : matrixFrobeniusNorm H ≤ 1) : clip H = H := by
  rw [clip, max_eq_left hH, inv_one, one_smul]

@[simp] theorem clip_zero : clip (0 : Mat d) = 0 := smul_zero _

theorem clip_neg (H : Mat d) : clip (-H) = -clip H := by
  have h : matrixFrobeniusNorm (-H) = matrixFrobeniusNorm H := by
    simpa using matrixFrobeniusNorm_smul (-1) H
  rw [clip, h, smul_neg, clip]

theorem clip_conj {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (H : Mat d) :
    clip (R * H * matTranspose R) = R * clip H * matTranspose R := by
  rw [clip, matrixFrobeniusNorm_conj hR, clip, Matrix.mul_smul, Matrix.smul_mul]

theorem clip_skew {H : Mat d} (hH : ∀ a b, H a b = -H b a) (a b : Fin d) :
    clip H a b = -clip H b a := by
  simp only [clip, Matrix.smul_apply, smul_eq_mul, hH a b, mul_neg]

/-- The clipped sum of the two species: the light one, and `amp` times the heavy one. -/
@[expose] noncomputable def clipPair (amp : ℝ) (H : Fin 2 → Mat d) : Mat d :=
  clip (skewPart (H 0)) + amp • clip (skewPart (H 1))

theorem continuous_clipPair (amp : ℝ) : Continuous (clipPair amp : (Fin 2 → Mat d) → Mat d) := by
  change Continuous fun H : Fin 2 → Mat d ↦ clip (skewPart (H 0)) + amp • clip (skewPart (H 1))
  have h (s : Fin 2) : Continuous fun H : Fin 2 → Mat d ↦ clip (skewPart (H s)) :=
    continuous_clip.comp (continuous_skewPart.comp (continuous_apply s))
  exact (h 0).add ((h 1).const_smul amp)

@[simp] theorem clipPair_zero (amp : ℝ) : clipPair amp (0 : Fin 2 → Mat d) = 0 := by
  simp [clipPair]

theorem clipPair_skew (amp : ℝ) (H : Fin 2 → Mat d) (a b : Fin d) :
    clipPair amp H a b = -clipPair amp H b a := by
  simp only [clipPair, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    clip_skew (skewPart_skew _) a b]
  ring

theorem abs_clipPair_le {amp : ℝ} (hamp : 0 ≤ amp) (H : Fin 2 → Mat d) (a b : Fin d) :
    |clipPair amp H a b| ≤ 1 + amp := by
  simp only [clipPair, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add (abs_clip_le _ a b) ?_)
  rw [abs_mul, abs_of_nonneg hamp]
  exact mul_le_of_le_one_right hamp (abs_clip_le _ a b)

/-- Without heavy points the clipped field is bounded by one. -/
theorem abs_clipPair_le_one (amp : ℝ) {H : Fin 2 → Mat d} (hH : H 1 = 0) (a b : Fin d) :
    |clipPair amp H a b| ≤ 1 := by
  simp only [clipPair, hH, skewPart_zero, clip_zero, smul_zero, add_zero]
  exact abs_clip_le _ a b

theorem clipPair_neg (amp : ℝ) (H : Fin 2 → Mat d) : clipPair amp (-H) = -clipPair amp H := by
  simp only [clipPair, Pi.neg_apply, skewPart_neg, clip_neg, smul_neg, neg_add]

theorem clipPair_conj (amp : ℝ) {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (H : Fin 2 → Mat d) :
    clipPair amp (fun s ↦ R * H s * matTranspose R) = R * clipPair amp H * matTranspose R := by
  simp only [clipPair, skewPart_conj, clip_conj hR, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

end QuenchedIntermittency.ShellGrowth
