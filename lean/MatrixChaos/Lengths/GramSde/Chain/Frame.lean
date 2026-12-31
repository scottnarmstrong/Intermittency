module

public import MatrixChaos.Lengths.GramSde.Unique.Sqrt
import Mathlib.LinearAlgebra.Matrix.Orthogonal

/-! # The orthogonal frame of a Gram matrix

`sections/06-pf-brownian.tex:47`: for `a > 0` and an invertible `H`, the matrix `O = √a · H (√(a HᵗH))⁻¹` is
orthogonal and `a Hᵗ M H = √Q (Oᵗ M O) √Q` for every `M`, where `Q = a HᵗH`. This is
`P(w) = P(w')^{1/2} R_E P(w')^{1/2}` with `Y_E = O(w')ᵗ Ξ_E O(w')`.
-/

public section

open Matrix MeasureTheory
open scoped MatrixOrder

namespace MatrixChaos

variable {d : ℕ}

/-- The frame `O = √a · H (√(a HᵗH))⁻¹` of an invertible `H` (the identity if `det H = 0`). -/
@[expose] noncomputable def gramFrame (a : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if H.det ≠ 0 then Real.sqrt a • (H * (CFC.sqrt (a • (Hᵀ * H)))⁻¹) else 1

private theorem sqrt_gram_symm (Q : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
  have := (CFC.sqrt_nonneg Q).isSelfAdjoint
  rwa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

private theorem gram_nonneg {a : ℝ} (ha : 0 ≤ a) (H : Matrix (Fin d) (Fin d) ℝ) :
    (0 : Matrix (Fin d) (Fin d) ℝ) ≤ a • (Hᵀ * H) :=
  smul_nonneg ha (by simpa using Matrix.posSemidef_conjTranspose_mul_self H |>.nonneg)

private theorem sqrt_gram_mul_self {a : ℝ} (ha : 0 ≤ a) (H : Matrix (Fin d) (Fin d) ℝ) :
    CFC.sqrt (a • (Hᵀ * H)) * CFC.sqrt (a • (Hᵀ * H)) = a • (Hᵀ * H) :=
  CFC.sqrt_mul_sqrt_self _ (gram_nonneg ha H)

private theorem isUnit_det_sqrt_gram {a : ℝ} (ha : 0 < a) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.det ≠ 0) : IsUnit (CFC.sqrt (a • (Hᵀ * H))).det := by
  have h := congrArg Matrix.det (sqrt_gram_mul_self ha.le H)
  rw [det_mul, det_smul, det_mul, det_transpose] at h
  rw [isUnit_iff_ne_zero]
  intro h0
  rw [h0, mul_zero] at h
  exact (mul_ne_zero (pow_ne_zero _ ha.ne') (mul_self_ne_zero.2 hH)) h.symm

/-- `a Hᵗ M H = √Q (Oᵗ M O) √Q` for `Q = a HᵗH` and the frame `O` of `H`. -/
theorem gramFrame_factor {a : ℝ} (ha : 0 < a) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.det ≠ 0)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    a • (Hᵀ * M * H) = CFC.sqrt (a • (Hᵀ * H)) * ((gramFrame a H)ᵀ * M * gramFrame a H) *
      CFC.sqrt (a • (Hᵀ * H)) := by
  have hu := isUnit_det_sqrt_gram ha hH
  set R := CFC.sqrt (a • (Hᵀ * H)) with hR
  have hOR : gramFrame a H * R = Real.sqrt a • H := by
    simp only [gramFrame, ne_eq, hH, not_false_eq_true, ↓reduceIte, Matrix.smul_mul,
      Matrix.mul_assoc]
    rw [← hR, nonsing_inv_mul _ hu, Matrix.mul_one]
  have e : R * ((gramFrame a H)ᵀ * M * gramFrame a H) * R =
      (gramFrame a H * R)ᵀ * M * (gramFrame a H * R) := by
    rw [transpose_mul, hR, sqrt_gram_symm]
    simp only [Matrix.mul_assoc]
  rw [e, hOR]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ha.le]

/-- The frame of an invertible `H` is orthogonal. -/
theorem gramFrame_mem {a : ℝ} (ha : 0 < a) (H : Matrix (Fin d) (Fin d) ℝ) :
    gramFrame a H ∈ orthogonalGroup (Fin d) ℝ := by
  by_cases hH : H.det = 0
  · simpa only [gramFrame, ne_eq, hH, not_true_eq_false, ↓reduceIte] using one_mem _
  have hu := isUnit_det_sqrt_gram ha hH
  rw [mem_orthogonalGroup_iff']
  simp only [gramFrame, ne_eq, hH, not_false_eq_true, ↓reduceIte]
  set R := CFC.sqrt (a • (Hᵀ * H)) with hR
  have hRi : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hR, sqrt_gram_symm]
  rw [transpose_smul, transpose_mul, hRi, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt ha.le]
  calc a • (R⁻¹ * Hᵀ * (H * R⁻¹)) = R⁻¹ * (a • (Hᵀ * H)) * R⁻¹ := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = 1 := by
        rw [← sqrt_gram_mul_self ha.le H, ← hR, Matrix.mul_assoc, Matrix.mul_assoc R R,
          mul_nonsing_inv _ hu, Matrix.mul_one, nonsing_inv_mul _ hu]

/-- The frame is a measurable function of the matrix. -/
theorem measurable_gramFrame (a : ℝ) : Measurable (gramFrame (d := d) a) := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hdet : Measurable fun H : Matrix (Fin d) (Fin d) ℝ => H.det :=
    (continuous_id.matrix_det).measurable
  have hinv : Measurable fun H : Matrix (Fin d) (Fin d) ℝ => H⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hdet.inv).smul (continuous_id.matrix_adjugate).measurable
  have hg : Measurable fun H : Matrix (Fin d) (Fin d) ℝ => Hᵀ * H :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  refine Measurable.ite (hdet (measurableSet_singleton 0).compl) ?_ measurable_const
  have hmul : Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => p.1 * p.2 :=
    (continuous_fst.matrix_mul continuous_snd).measurable
  have hm : Measurable fun H : Matrix (Fin d) (Fin d) ℝ => H * (CFC.sqrt (a • (Hᵀ * H)))⁻¹ :=
    hmul.comp (measurable_id.prodMk (hinv.comp (gramSqrt_measurable (hg.const_smul a))))
  exact hm.const_smul (Real.sqrt a)

end MatrixChaos
