module

public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Principal two-dimensional areas of positive semidefinite matrices. -/

public section

open Matrix

namespace MatrixChaos.Energy

variable {d : ℕ}

/-- The square root of the principal Gram determinant on two coordinates. -/
@[expose] noncomputable def principalArea (e : Fin 2 → Fin d) (D : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (D.submatrix e e).det

theorem continuous_principalArea (e : Fin 2 → Fin d) : Continuous (principalArea e) := by
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  exact continuous_matrix fun a b => continuous_id.matrix_elem (e a) (e b)

theorem principalArea_smul (e : Fin 2 → Fin d) {c : ℝ} (hc : 0 ≤ c)
    (D : Matrix (Fin d) (Fin d) ℝ) : principalArea e (c • D) = c * principalArea e D := by
  change Real.sqrt ((c • D.submatrix e e).det) = _
  rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rfl

private theorem psd_symm {n : Type*} {D : Matrix n n ℝ} (hD : D.PosSemidef) (i j : n) :
    D i j = D j i := by
  simpa only [conjTranspose_apply, star_trivial] using congrFun (congrFun hD.1.eq j) i

private theorem det_two_add_ge {B C : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) : B.det ≤ (B + C).det := by
  have hb : B 0 1 ^ 2 ≤ B 0 0 * B 1 1 := by
    have h := hB.det_nonneg
    rw [Matrix.det_fin_two, ← psd_symm hB 0 1, ← pow_two] at h
    exact sub_nonneg.mp h
  have hc : C 0 1 ^ 2 ≤ C 0 0 * C 1 1 := by
    have h := hC.det_nonneg
    rw [Matrix.det_fin_two, ← psd_symm hC 0 1, ← pow_two] at h
    exact sub_nonneg.mp h
  have hx := mul_nonneg (hB.diag_nonneg (i := 0)) (hC.diag_nonneg (i := 1))
  have hy := mul_nonneg (hB.diag_nonneg (i := 1)) (hC.diag_nonneg (i := 0))
  have hsq : (B 0 1 * C 0 1) ^ 2 ≤ (B 0 0 * C 1 1) * (B 1 1 * C 0 0) := by
    rw [mul_pow, show (B 0 0 * C 1 1) * (B 1 1 * C 0 0) =
      (B 0 0 * B 1 1) * (C 0 0 * C 1 1) by ring]
    exact mul_le_mul hb hc (sq_nonneg _) (mul_nonneg hB.diag_nonneg hB.diag_nonneg)
  have hmix : 2 * (B 0 1 * C 0 1) ≤ B 0 0 * C 1 1 + B 1 1 * C 0 0 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right h.le (add_nonneg hx hy)
    have h'' := sq_nonneg (B 0 0 * C 1 1 - B 1 1 * C 0 0)
    have hpos : 0 < 2 * (B 0 1 * C 0 1) := (add_nonneg hx hy).trans_lt h
    have h''' := mul_lt_mul_of_pos_left h hpos
    nlinarith only [h', h'', h''', hsq]
  simp only [Matrix.det_fin_two, Matrix.add_apply, ← psd_symm hB 0 1, ← psd_symm hC 0 1]
  nlinarith only [hmix, hc]

private theorem trace_smul_one_sub_psd {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosSemidef) :
    (D.trace • (1 : Matrix (Fin d) (Fin d) ℝ) - D).PosSemidef := by
  let U := hD.1.eigenvectorUnitary
  have hd : (diagonal (fun i => D.trace - hD.1.eigenvalues i)).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    rw [hD.1.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (f := hD.1.eigenvalues) (fun j _ => hD.eigenvalues_nonneg j)
      (Finset.mem_univ i)
  have he : D.trace • (1 : Matrix (Fin d) (Fin d) ℝ) - D =
      (U : Matrix (Fin d) (Fin d) ℝ) * diagonal (fun i => D.trace - hD.1.eigenvalues i) *
        (star U : Matrix (Fin d) (Fin d) ℝ) := by
    have hdiag : diagonal (fun i => D.trace - hD.1.eigenvalues i) =
        diagonal (fun _ : Fin d => D.trace) - diagonal hD.1.eigenvalues :=
      (diagonal_sub (fun _ : Fin d => D.trace) hD.1.eigenvalues).symm
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← Unitary.coe_star, Unitary.coe_mul_star_self]
    · simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, RCLike.ofReal_real_eq_id, Function.id_comp] using hD.1.spectral_theorem
  rw [he]
  exact hd.mul_mul_conjTranspose_same _

private theorem gram_submatrix (e : Fin 2 → Fin d) (H D : Matrix (Fin d) (Fin d) ℝ) :
    (Hᵀ * D * H).submatrix e e = (H.submatrix id e)ᵀ * D * H.submatrix id e := by
  ext a b
  rfl

/-- A positive semidefinite matrix stretches a two-dimensional area by at most its trace
when used as the quadratic form for that area. -/
theorem principalArea_conj_le (e : Fin 2 → Fin d) (H : Matrix (Fin d) (Fin d) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosSemidef) :
    principalArea e (Hᵀ * D * H) ≤ D.trace * wedgeNorm (fun a => H.col (e a)) := by
  let K := H.submatrix id e
  have hB : (Kᵀ * D * K).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same K
  have hC : (Kᵀ * (D.trace • (1 : Matrix (Fin d) (Fin d) ℝ) - D) * K).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (trace_smul_one_sub_psd hD).conjTranspose_mul_mul_same K
  have he : Kᵀ * D * K + Kᵀ * (D.trace • (1 : Matrix (Fin d) (Fin d) ℝ) - D) * K =
      D.trace • (Kᵀ * K) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
  change Real.sqrt ((Hᵀ * D * H).submatrix e e).det ≤ _
  rw [gram_submatrix]
  calc
    _ ≤ Real.sqrt (D.trace • (Kᵀ * K)).det := Real.sqrt_le_sqrt (he ▸ det_two_add_ge hB hC)
    _ = _ := by
      rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (sq_nonneg D.trace),
        Real.sqrt_sq hD.trace_nonneg]
      rfl

/-- Vanishing principal two-dimensional areas force a trace-one PSD matrix to have rank one. -/
theorem rank_eq_one_of_principalArea_eq_zero {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.PosSemidef) (htr : D.trace = 1) (hz : ∀ e : Fin 2 → Fin d, principalArea e D = 0) :
    D.rank = 1 := by
  classical
  have hdiag : ∃ i, 0 < D i i := by
    by_contra! h
    have h0 : D.trace = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) hD.diag_nonneg
    exact one_ne_zero (htr.symm.trans h0)
  obtain ⟨i, hi⟩ := hdiag
  have hm (j : Fin d) : D i i * D j j = D i j ^ 2 := by
    let e : Fin 2 → Fin d := ![i, j]
    have hn := (hD.submatrix e).det_nonneg
    have he := Real.sq_sqrt hn
    change principalArea e D ^ 2 = _ at he
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), Matrix.det_fin_two] at he
    change 0 = D i i * D j j - D i j * D j i at he
    rw [← psd_symm hD i j, ← pow_two] at he
    exact sub_eq_zero.mp he.symm
  have hcol (j : Fin d) : D.col j = (D i j / D i i) • D.col i := by
    let a := D i j / D i i
    let v := Pi.single j (1 : ℝ) - a • Pi.single i 1
    have hq : v ⬝ᵥ (D *ᵥ v) = 0 := by
      simp only [v, mulVec_sub, mulVec_smul, mulVec_single_one, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, single_dotProduct, one_mul, col_apply, smul_eq_mul]
      rw [← psd_symm hD i j]
      dsimp only [a]
      field_simp
      nlinarith only [hm j]
    have hker : D *ᵥ v = 0 := hD.dotProduct_mulVec_zero_iff.mp
      (by simpa only [star_trivial] using hq)
    exact sub_eq_zero.mp (by simpa only [v, mulVec_sub, mulVec_smul, mulVec_single_one] using hker)
  let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun k _ => D k i
  let B : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j => D i j / D i i
  have hAB : D = A * B := by
    ext k j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    exact (congrFun (hcol j) k).trans (mul_comm _ _)
  have hle : D.rank ≤ 1 := by
    rw [hAB]
    exact (Matrix.rank_mul_le_left _ _).trans A.rank_le_width
  have hlo : 1 ≤ D.rank := by
    let r : Fin 1 → Fin d := fun _ => i
    have hdet : (D.submatrix r r).det ≠ 0 := by
      rw [Matrix.det_fin_one]
      exact hi.ne'
    have h := Matrix.rank_submatrix_le D r r
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at h
    exact h
  exact le_antisymm hle hlo

end MatrixChaos.Energy
