module

public import AnomalousScaling.Model.Core.Rotation
public import MatrixChaos.Brownian.Api.Symmetries
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import MatrixChaos.Spectra.Flow
import MatrixChaos.Brownian.Law.Transpose
import MatrixChaos.Frozen.exists_isContinuousVersion_brownianSL
import MatrixChaos.Spectra.Moments.Mass
import MatrixChaos.Spectra.QR.Algebra
import ScalarMultifractal.QR.Law.Norms
import ScalarMultifractal.QR.Pointwise.Adapted
import ScalarMultifractal.SigmaOne.Rate.Minimum

/-! # The normalized logarithm of the largest singular value (Lemma 9.4)

Source: `sections/09-thin.tex:46-49`. `Z_t = t⁻¹ log(e^{-t} σ₁(F_t)²)`, its relation to
`log σ₁(F_t)`, and the bound `Z_t ≥ -1`. The estimates are proved for `F_tᵗ`, a left Brownian motion
on `SL(d)`, in a version of determinant one for every `ω`. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos Homogenization
open scoped NNReal

namespace ScalarMultifractal.SigmaOne.Law

variable {d : ℕ}

/-- `t⁻¹ log(e^{-t} σ₁(A)²)`, so that `Z_t = normRate t F_t`. -/
@[expose] noncomputable def normRate (t : ℝ≥0) (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (t : ℝ)⁻¹ * Real.log (Real.exp (-(t : ℝ)) * Book.Ch02.matrixOperatorNorm A ^ 2)

theorem normRate_transpose_eq {t : ℝ≥0} (ht : 0 < t) {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : 0 < matrixOpNorm X) : normRate t Xᵀ = 2 * Real.log (matrixOpNorm X) / t - 1 := by
  have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
  rw [normRate, ← QR.Law.matrixOpNorm_eq_matrixOperatorNorm, Spectra.matrixOpNorm_transpose,
    Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hX.ne'), Real.log_exp, Real.log_pow]
  field_simp
  push_cast
  ring

/-- `λ_j ≤ max_i λ_i ≤ log σ₁(X)`. -/
theorem sup_qrLog_le_log_matrixOpNorm [NeZero d] {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.det ≠ 0) :
    0 < matrixOpNorm X ∧
      Finset.univ.sup' Finset.univ_nonempty (qrLog X hX) ≤ Real.log (matrixOpNorm X) := by
  have h := (QR.Pointwise.qr_norm_bounds X hX).1
  have h0 := (Real.exp_pos _).trans_le h
  exact ⟨h0, (Real.le_log_iff_exp_le h0).2 h⟩

/-- `Z_t ≥ -1`, because `max_i λ_i ≥ 0` when `det X = 1`. -/
theorem neg_one_le_normRate_transpose [NeZero d] {t : ℝ≥0} (ht : 0 < t)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.det = 1) : -1 ≤ normRate t Xᵀ := by
  have hX0 : X.det ≠ 0 := by rw [hX]; exact one_ne_zero
  obtain ⟨h0, h1⟩ := sup_qrLog_le_log_matrixOpNorm hX0
  have h2 := (Rate.sup_nonneg_of_sum_eq_zero
    (qrLog_mem_sumZero X hX0 (by rw [hX, abs_one]))).trans h1
  rw [normRate_transpose_eq ht h0]
  have : 0 ≤ 2 * Real.log (matrixOpNorm X) / t := by positivity
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- `F_tᵗ` has a version of determinant one for every `ω`, a left Brownian motion on `SL(d)`. -/
theorem exists_transpose_version (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ V : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ t, Measurable (V t)) ∧
      (∀ t, V t =ᵐ[P] leftBrownian (hG.transpose hd) 1 t) ∧ (∀ t ω, (V t ω).det = 1) ∧
      ∀ t, ∀ᵐ ω ∂P, brownianSL hG t ω = (V t ω)ᵀ := by
  obtain ⟨Y₀, hY₀⟩ := exists_isContinuousVersion_brownianSL hG
  obtain ⟨Y, hY, hdet, -, -⟩ := QR.Pointwise.exists_version_det_eq_one hd hG hY₀
  refine ⟨fun t ω => (Y t ω)ᵀ,
    fun t => continuous_id.matrix_transpose.measurable.comp (hY.1 t), fun t => ?_,
    fun t ω => by rw [det_transpose, hdet], fun t => ?_⟩
  · filter_upwards [hY.2.2 t, hG.transpose_brownianSL_ae_eq (hG.transpose hd) t] with ω h h1
    rw [h, h1]
  · filter_upwards [hY.2.2 t] with ω h
    rw [transpose_transpose, h]

end ScalarMultifractal.SigmaOne.Law
