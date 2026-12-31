module

public import MatrixChaos.Lengths.GramSde.Law.Comp.Chain
import MatrixChaos.Lengths.GramSde.Law.Hyp2.Box
import MatrixChaos.Lengths.GramSde.Law.Hyp.Diff
import MatrixChaos.Triadic.Mart.Mean
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The comparator chain is positive semidefinite with deterministic determinant

`sections/06-pf-brownian.tex:47`. `exp A` of a symmetric `A` is positive semidefinite with
`det exp A = e^{tr A}`; `R^E = Oᵗ T(ΔS) O` has `det R^E = φ^{-d}` because `tr ΔS = 0`, so
`Q_{k+1} = √Q_k R^E √Q_k` is positive semidefinite with `det Q_k = φ^{-dk}` and `tr Q_{k+1} = tr(Q_k R^E)`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- `exp A` of a symmetric `A` is positive semidefinite with determinant `e^{tr A}`. -/
theorem posSemidef_det_exp {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) :
    (exp A).PosSemidef ∧ (exp A).det = Real.exp A.trace := by
  obtain ⟨U, l, hU, -, rfl⟩ := gram_exists_spectral
    (by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA)
  have hU1 := (mem_orthogonalGroup_iff (Fin d) ℝ).1 hU
  have hU2 := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hU
  have he : exp (U * diagonal l * Uᵀ) = U * diagonal (fun i => Real.exp (l i)) * Uᵀ := by
    rw [Triadic.matrixExp_orthogonalConj hU, Matrix.exp_diagonal]
    have h : (exp l : Fin d → ℝ) = fun i => Real.exp (l i) := by
      funext i
      simp [Real.exp_eq_exp_ℝ]
    rw [h]
  rw [he]
  refine ⟨?_, ?_⟩
  · have hD : (diagonal fun i => Real.exp (l i)).PosSemidef := by
      rw [posSemidef_diagonal_iff]; exact fun i => (Real.exp_pos _).le
    simpa [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U
  · have : U.det * Uᵀ.det = 1 := by rw [← det_mul, hU1, det_one]
    rw [det_mul, det_mul, det_diagonal, mul_comm _ Uᵀ.det, ← mul_assoc, mul_comm _ U.det, this,
      one_mul, trace_mul_cycle, hU2, Matrix.one_mul, trace_diagonal, Real.exp_sum]

/-- `R^E = Oᵗ T(ΔS) O` is positive semidefinite of determinant `φ^{-d}`. -/
theorem gramCompIncr_posSemidef_det (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {φ : ℝ} (hφ : 0 < φ)
    (s δ : ℝ≥0) (ω : Ω) :
    (gramCompIncr hG β φ s δ ω).PosSemidef ∧ (gramCompIncr hG β φ s δ ω).det = (φ⁻¹) ^ d := by
  have hO := (mem_orthogonalGroup_iff (Fin d) ℝ).1 (gramFrameAt_mem hG β s ω)
  have hsym : ((2 * β) • gramDS G s δ ω)ᵀ = (2 * β) • gramDS G s δ ω := by
    simp [gramDS, gramSym, add_comm]
  have htr : ((2 * β) • gramDS G s δ ω).trace = 0 := by
    simp [gramDS, gramSym, trace_add, trace_sub, hG.traceless]
  obtain ⟨h1, h2⟩ := posSemidef_det_exp hsym
  have hT : (gramT β φ (gramDS G s δ ω)).PosSemidef := h1.smul (inv_nonneg.2 hφ.le)
  refine ⟨?_, ?_⟩
  · simpa [gramCompIncr, conjTranspose_eq_transpose_of_trivial] using
      hT.mul_mul_conjTranspose_same (gramFrameAt hG β s ω)ᵀ
  · have : (gramFrameAt hG β s ω)ᵀ.det * (gramFrameAt hG β s ω).det = 1 := by
      have h := congrArg Matrix.det hO
      rw [det_mul, det_transpose, det_one] at h
      rw [det_transpose]
      exact h
    rw [gramCompIncr, det_mul, det_mul, gramT, det_smul, h2, htr, Real.exp_zero, Fintype.card_fin]
    linear_combination (φ⁻¹ ^ d) * this

/-- The comparator chain started at `1` is positive semidefinite with `det Q_k = φ^{-dk}`. -/
theorem gramComp_posSemidef_det (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {φ : ℝ} (hφ : 0 < φ)
    (δ : ℝ≥0) {Q0 : Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω} (hω : Q0 ω = 1) (k : ℕ) :
    (gramComp hG β φ δ Q0 k ω).PosSemidef ∧ (gramComp hG β φ δ Q0 k ω).det = (φ⁻¹) ^ (d * k) := by
  induction k with
  | zero => exact ⟨by simpa [gramComp, hω] using (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef), by simp [gramComp, hω]⟩
  | succ k ih =>
    obtain ⟨hQ, hdet⟩ := ih
    obtain ⟨hR, hRdet⟩ := gramCompIncr_posSemidef_det hG β hφ ((k : ℝ≥0) * δ) δ ω
    have hS : (CFC.sqrt (gramComp hG β φ δ Q0 k ω)).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    have hSS := CFC.sqrt_mul_sqrt_self (gramComp hG β φ δ Q0 k ω) (Matrix.nonneg_iff_posSemidef.2 hQ)
    refine ⟨?_, ?_⟩
    · have hSt : (CFC.sqrt (gramComp hG β φ δ Q0 k ω))ᵀ = CFC.sqrt (gramComp hG β φ δ Q0 k ω) := by
        simpa [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
      simpa [gramComp, hSt, conjTranspose_eq_transpose_of_trivial] using
        hR.conjTranspose_mul_mul_same (CFC.sqrt (gramComp hG β φ δ Q0 k ω))
    · have : (gramComp hG β φ δ Q0 (k + 1) ω).det = (CFC.sqrt (gramComp hG β φ δ Q0 k ω)).det *
          (CFC.sqrt (gramComp hG β φ δ Q0 k ω)).det * (gramCompIncr hG β φ ((k : ℝ≥0) * δ) δ ω).det := by
        simp only [gramComp, det_mul]; ring
      rw [this, ← det_mul, hSS, hdet, hRdet, ← pow_add]
      ring_nf

end MatrixChaos
