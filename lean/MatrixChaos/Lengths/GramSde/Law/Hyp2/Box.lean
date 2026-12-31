module

public import MatrixChaos.Lengths.GramSde.Unique.Event
import MatrixChaos.Lengths.GramSde.Law.Hyp.Orth
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # A positive semidefinite matrix with bounded trace and determinant bounded below is in a box

`sections/06-pf-brownian.tex:47`. If `A ≥ 0`, `tr A ≤ L` and `det A ≥ c > 0`, then the eigenvalues satisfy
`λ_i ≥ det A / L^{d-1} ≥ c / L^{d-1}` and `|A|_F ≤ tr A ≤ L`: `A ∈ gramBox n` once `n ≥ L` and
`n ≥ L^{d-1}/c`.
-/

public section

open Matrix
open scoped MatrixOrder

namespace MatrixChaos

variable {d : ℕ}

/-- The spectral decomposition of a real symmetric matrix with an orthogonal frame. -/
theorem gram_exists_spectral {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (l : Fin d → ℝ), U ∈ orthogonalGroup (Fin d) ℝ ∧
      (A.PosSemidef → ∀ i, 0 ≤ l i) ∧ A = U * diagonal l * Uᵀ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ), hA.eigenvalues, ?_,
    fun h => h.eigenvalues_nonneg, ?_⟩
  · simp
  · simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hA.spectral_theorem

/-- `|A|_F ≤ tr A` for a positive semidefinite matrix. -/
theorem frobNorm_le_trace {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    frobNorm A ≤ A.trace := by
  obtain ⟨U, l, hU, hl', rfl⟩ := gram_exists_spectral hA.isHermitian
  have hl := hl' hA
  have hU1 := (mem_orthogonalGroup_iff (Fin d) ℝ).1 hU
  have hU2 := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hU
  have hF := frobNorm_conj_orth (O := Uᵀ) ((mem_orthogonalGroup_iff' (Fin d) ℝ).2 hU1) (diagonal l)
  rw [transpose_transpose] at hF
  rw [hF, trace_mul_cycle, hU2, Matrix.one_mul, trace_diagonal]
  have hsq : frobNorm (diagonal l) ^ 2 ≤ (∑ i, l i) ^ 2 := by
    rw [frobNorm_sq_eq_sum_entries, sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j, (diagonal l i j) ^ 2 = l i * l i := by
          simp [diagonal_apply, sq, Finset.sum_ite_eq]
      _ ≤ ∑ j, l i * l j := by
          simpa using Finset.single_le_sum (f := fun j => l i * l j)
            (fun j _ => mul_nonneg (hl i) (hl j)) (Finset.mem_univ i)
  exact (pow_le_pow_iff_left₀ (frobNorm_nonneg _) (Finset.sum_nonneg fun i _ => hl i)
    two_ne_zero).1 hsq

/-- A positive semidefinite `A` with `tr A ≤ L` and `det A ≥ c > 0` lies in `gramBox n`. -/
theorem mem_gramBox_of_trace_det {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) {n L c : ℝ}
    (hc : 0 < c) (hL : 0 < L) (htr : A.trace ≤ L) (hdet : c ≤ A.det) (hn : L ≤ n)
    (hn' : L ^ (d - 1) / c ≤ n) : A ∈ gramBox n := by
  obtain ⟨U, l, hU, hl', rfl⟩ := gram_exists_spectral hA.isHermitian
  have hl := hl' hA
  have hU1 := (mem_orthogonalGroup_iff (Fin d) ℝ).1 hU
  have hU2 := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hU
  have htr' : (U * diagonal l * Uᵀ).trace = ∑ i, l i := by
    rw [trace_mul_cycle, hU2, Matrix.one_mul, trace_diagonal]
  have hdet' : (U * diagonal l * Uᵀ).det = ∏ i, l i := by
    have : U.det * Uᵀ.det = 1 := by rw [← det_mul, hU1, det_one]
    rw [det_mul, det_mul, det_diagonal, mul_comm _ Uᵀ.det, ← mul_assoc, mul_comm _ U.det, this, one_mul]
  have htr0 := htr
  rw [htr'] at htr
  rw [hdet'] at hdet
  have hle (i : Fin d) : l i ≤ L := le_trans (Finset.single_le_sum (fun j _ => hl j)
    (Finset.mem_univ i)) htr
  have hn0 : 0 < n := hL.trans_le hn
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    have hD : (diagonal fun i => l i - n⁻¹).PosSemidef := by
      rw [posSemidef_diagonal_iff]
      intro i
      have h1 : c ≤ l i * L ^ (d - 1) := by
        refine hdet.trans ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        refine mul_le_mul_of_nonneg_left ?_ (hl i)
        calc ∏ j ∈ Finset.univ.erase i, l j ≤ ∏ _j ∈ Finset.univ.erase i, L :=
              Finset.prod_le_prod₀ (fun j _ => hl j) fun j _ => hle j
          _ = L ^ (d - 1) := by simp
      have h2 : n⁻¹ ≤ l i := by
        have h3 : L ^ (d - 1) ≤ n * c := (div_le_iff₀ hc).1 hn'
        have h4 : 1 ≤ n * l i := le_of_mul_le_mul_left
          (by nlinarith [mul_le_mul_of_nonneg_left h3 (hl i)]) hc
        have := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hn0.le)
        rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul] at this
      exact sub_nonneg.2 h2
    have e : U * diagonal l * Uᵀ - n⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) =
        U * diagonal (fun i => l i - n⁻¹) * Uᵀ := by
      have hdg : (diagonal fun i => l i - n⁻¹) = diagonal l - n⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext i j
        by_cases h : i = j <;> simp [one_apply, h]
      rw [hdg]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    rw [e]
    simpa [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U
  · exact (frobNorm_le_trace hA).trans (htr0.trans hn)

end MatrixChaos
