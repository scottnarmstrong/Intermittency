module

public import MatrixChaos.Spectra.QR.Decomposition
public import MatrixChaos.Frozen.Defs.wedgeNorm
import MatrixChaos.Lengths.Gen.Moments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Gram volumes, products and bounds for QR logs -/

public section

open Matrix Finset

namespace MatrixChaos

variable {d k : ℕ}

private theorem qr_prefix_indices (hk : k ≤ d) :
    (univ : Finset (Fin k)).map (Fin.castLEEmb hk) = univ.filter (fun i : Fin d => i.val < k) := by
  ext i
  simp only [mem_map, mem_univ, true_and, mem_filter, Fin.coe_castLEEmb]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩

private theorem qr_prefix_mul (hk : k ≤ d) (A R : Matrix (Fin d) (Fin d) ℝ)
    (hR : R.IsUpperTriangular) :
    (A * R).submatrix id (Fin.castLE hk) =
      A.submatrix id (Fin.castLE hk) * R.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, id_eq]
  calc
    _ = ∑ a ∈ univ.filter (fun a : Fin d => a.val < k), A i a * R a (Fin.castLE hk j) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro a _ ha
      have hak : k ≤ a.val := Nat.le_of_not_gt fun h => ha (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hz : R a (Fin.castLE hk j) = 0 := hR (j.isLt.trans_le hak)
      exact mul_eq_zero_of_right _ hz
    _ = _ := by
      rw [← qr_prefix_indices hk]
      exact sum_map _ _ _

private theorem qr_wedge_eq_prod_diagonal (hk : k ≤ d)
    {Q R : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ orthogonalGroup (Fin d) ℝ)
    (hR : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    wedgeNorm (fun i => (Q * R).col (Fin.castLE hk i)) =
      ∏ i : Fin k, R (Fin.castLE hk i) (Fin.castLE hk i) := by
  let S := R.submatrix (Fin.castLE hk) (Fin.castLE hk)
  let U := Q.submatrix id (Fin.castLE hk)
  let X := (Q * R).submatrix id (Fin.castLE hk)
  change Real.sqrt (Xᵀ * X).det = _
  have hU : Uᵀ * U = 1 := by
    have hQt := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ
    ext i j
    rw [show (Uᵀ * U) i j = (Qᵀ * Q) (Fin.castLE hk i) (Fin.castLE hk j) from rfl, hQt]
    simp only [one_apply, (Fin.castLE_injective hk).eq_iff]
  have hS : S.IsUpperTriangular := fun _ _ hij => hR hij
  rw [show X = U * S from qr_prefix_mul hk Q R hR,
    transpose_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
    Matrix.det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs, det_of_isUpperTriangular hS]
  exact abs_of_nonneg (prod_nonneg fun i _ => (hdiag (Fin.castLE hk i)).le)

private theorem qr_log_wedge_eq_sum (hk : k ≤ d)
    {Q R : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ orthogonalGroup (Fin d) ℝ)
    (hR : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i) :
    Real.log (wedgeNorm (fun i => (Q * R).col (Fin.castLE hk i))) =
      ∑ i : Fin k, Real.log (R (Fin.castLE hk i) (Fin.castLE hk i)) := by
  rw [qr_wedge_eq_prod_diagonal hk hQ hR hdiag, Real.log_prod fun i _ => (hdiag _).ne']

/-- The sum of the first QR logs is the logarithm of the volume of the first columns. -/
theorem prefixSum_qrLog_eq_log_wedgeNorm (G : Matrix (Fin d) (Fin d) ℝ)
    (hG : G.det ≠ 0) (k : ℕ) (hk : k ≤ d) :
    prefixSum k hk (qrLog G hG) = Real.log (wedgeNorm fun i => G.col (Fin.castLE hk i)) := by
  obtain ⟨hGqr, hR, hdiag⟩ := qrFrame_transpose_mul_spec G hG
  have h := qr_log_wedge_eq_sum hk (qrFrame_mem_orthogonalGroup G hG) hR
    (fun i => (hdiag i).symm ▸ Real.exp_pos _)
  rw [← hGqr] at h
  simp_rw [hdiag, Real.log_exp] at h
  rw [h, prefixSum, ← qr_prefix_indices hk, sum_map]
  rfl

/-- The QR log-vector of `Q * R` is the logarithm of the positive diagonal of the triangular factor `R`. -/
theorem qrLog_eq_log_diagonal {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) (hR : R.IsUpperTriangular)
    (hdiag : ∀ i, 0 < R i i) (hdet : (Q * R).det ≠ 0) (i : Fin d) :
    qrLog (Q * R) hdet i = Real.log (R i i) := by
  have hp (k : ℕ) (hk : k ≤ d) :
      ∑ j : Fin k, qrLog (Q * R) hdet (Fin.castLE hk j) =
        ∑ j : Fin k, Real.log (R (Fin.castLE hk j) (Fin.castLE hk j)) := by
    rw [← qr_log_wedge_eq_sum hk hQ hR hdiag,
      ← prefixSum_qrLog_eq_log_wedgeNorm (Q * R) hdet k hk, prefixSum,
      ← qr_prefix_indices hk, sum_map]
    rfl
  have hs := hp (i.val + 1) i.isLt
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hs
  have hi : Fin.castLE i.isLt (Fin.last i.val) = i := Fin.ext rfl
  simpa only [Fin.castLE_castSucc, hp i.val i.isLt.le, hi, add_right_inj] using hs

/-- The diagonal of a product of upper triangular matrices is the product of the diagonals. -/
theorem qr_triangular_mul_diagonal {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin d) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hj | hj
    · rw [hA hj, zero_mul]
    · rw [hB hj, mul_zero]
  · exact fun h => (h (mem_univ _)).elim

/-- Left multiplication adds the QR logs computed in the current QR frame. -/
theorem qrLog_mul (B G : Matrix (Fin d) (Fin d) ℝ) (hB : B.det ≠ 0) (hG : G.det ≠ 0) :
    qrLog (B * G) (by rw [Matrix.det_mul]; exact mul_ne_zero hB hG) =
      qrLog (B * qrFrame G hG)
        (by
          rw [Matrix.det_mul]
          exact mul_ne_zero hB
            ((Matrix.UnitaryGroup.det_isUnit ⟨_, qrFrame_mem_orthogonalGroup G hG⟩).ne_zero)) +
        qrLog G hG := by
  let Q := qrFrame G hG
  let R := Qᵀ * G
  have hBQ : (B * Q).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hB
      ((Matrix.UnitaryGroup.det_isUnit ⟨Q, qrFrame_mem_orthogonalGroup G hG⟩).ne_zero)
  let U := qrFrame (B * Q) hBQ
  let S := Uᵀ * (B * Q)
  obtain ⟨hGqr, hR, hr⟩ := qrFrame_transpose_mul_spec G hG
  obtain ⟨hBQqr, hS, hs⟩ := qrFrame_transpose_mul_spec (B * Q) hBQ
  have he : B * G = U * (S * R) := by
    change B * G = qrFrame (B * Q) hBQ * (S * R)
    rw [← Matrix.mul_assoc, ← hBQqr]
    change B * G = (B * Q) * R
    rw [Matrix.mul_assoc, ← hGqr]
  have hpos (i : Fin d) : 0 < (S * R) i i := by
    rw [qr_triangular_mul_diagonal hS hR, hs, hr]
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  funext i
  simp only [Pi.add_apply]
  have hdet : (U * (S * R)).det ≠ 0 := he ▸ (by
    rw [Matrix.det_mul]
    exact mul_ne_zero hB hG : (B * G).det ≠ 0)
  have he' : qrLog (B * G) (by rwa [← he] at hdet) i = qrLog (U * (S * R)) hdet i := by
    simp only [qrLog, he]
  rw [he']
  rw [qrLog_eq_log_diagonal (qrFrame_mem_orthogonalGroup (B * Q) hBQ)
    (hS.mul hR) hpos, qr_triangular_mul_diagonal hS hR, hs, hr, ← Real.exp_add, Real.log_exp]

/-- The sum of all QR logs is the logarithm of the absolute determinant. -/
theorem sum_qrLog_eq_log_abs_det (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.det ≠ 0) :
    ∑ i, qrLog G hG i = Real.log |G.det| := by
  have h := prefixSum_qrLog_eq_log_wedgeNorm G hG d le_rfl
  simp only [prefixSum, Fin.isLt, filter_true, Fin.castLE_rfl, id_eq] at h
  rw [h]
  change Real.log (Real.sqrt (Gᵀ * G).det) = _
  rw [Matrix.det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- A matrix with determinant of absolute value one has sum-zero QR logs. -/
theorem qrLog_mem_sumZero (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.det ≠ 0)
    (hdet : |G.det| = 1) : qrLog G hG ∈ sumZero d := by
  change ∑ i, qrLog G hG i = 0
  rw [sum_qrLog_eq_log_abs_det, hdet, Real.log_one]

open scoped Matrix.Norms.L2Operator in
/-- Every entry of a matrix is bounded by its operator norm. -/
theorem qr_abs_entry_le_matrixOpNorm (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |A i j| ≤ matrixOpNorm A := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  let v : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ e.ofLp)
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have hv : v i = A i j := by
    change (A *ᵥ Pi.single j 1) i = A i j
    rw [mulVec_single_one]
    rfl
  calc
    |A i j| = ‖v i‖ := by rw [hv, Real.norm_eq_abs]
    _ ≤ ‖v‖ := PiLp.norm_apply_le v i
    _ ≤ matrixOpNorm A := by
      simpa only [he, mul_one, matrixOpNorm, l2_opNorm_toEuclideanCLM] using A.l2_opNorm_mulVec e

open scoped Matrix.Norms.L2Operator in
/-- The operator norm is unchanged by orthogonal factors on both sides. -/
theorem qr_matrixOpNorm_orthogonal_mul_mul
    {U V : Matrix (Fin d) (Fin d) ℝ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) (hV : V ∈ orthogonalGroup (Fin d) ℝ) :
    matrixOpNorm (U * A * V) = matrixOpNorm A := by
  simp only [matrixOpNorm, l2_opNorm_toEuclideanCLM,
    CStarRing.norm_mul_mem_unitary _ hV, CStarRing.norm_mem_unitary_mul _ hU]

/-- Each positive QR diagonal is between the reciprocal inverse norm and the operator norm. -/
theorem qrLog_exp_bounds (Γ Ξ : Matrix (Fin d) (Fin d) ℝ)
    (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) (hG : (Γ * Ξ).det ≠ 0) (i : Fin d) :
    (matrixOpNorm Γ⁻¹)⁻¹ ≤ Real.exp (qrLog (Γ * Ξ) hG i) ∧
      Real.exp (qrLog (Γ * Ξ) hG i) ≤ matrixOpNorm Γ := by
  let Q := qrFrame (Γ * Ξ) hG
  let R := Qᵀ * (Γ * Ξ)
  have hQ : Q ∈ orthogonalGroup (Fin d) ℝ := qrFrame_mem_orthogonalGroup (Γ * Ξ) hG
  have hQt : Qᵀ ∈ orthogonalGroup (Fin d) ℝ := transpose_mem_unitaryGroup_iff.mpr hQ
  have hΞt : Ξᵀ ∈ orthogonalGroup (Fin d) ℝ := transpose_mem_unitaryGroup_iff.mpr hΞ
  obtain ⟨_, hR, hdiag⟩ := qrFrame_transpose_mul_spec (Γ * Ξ) hG
  have hΓ : IsUnit Γ.det := isUnit_iff_ne_zero.mpr fun hz => by
    apply hG
    rw [Matrix.det_mul, hz, zero_mul]
  have hr' : R⁻¹ = Ξᵀ * Γ⁻¹ * Q := by
    apply Matrix.inv_eq_left_inv
    change Ξᵀ * Γ⁻¹ * Q * (Qᵀ * (Γ * Ξ)) = 1
    rw [Matrix.mul_assoc (Ξᵀ * Γ⁻¹), ← Matrix.mul_assoc Q, (mem_orthogonalGroup_iff _ _).mp hQ,
      Matrix.one_mul, Matrix.mul_assoc Ξᵀ, ← Matrix.mul_assoc Γ⁻¹,
      Matrix.nonsing_inv_mul Γ hΓ, Matrix.one_mul, (mem_orthogonalGroup_iff' _ _).mp hΞ]
  have hRu : IsUnit R.det := by
    rw [det_of_isUpperTriangular hR]
    exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun j _ =>
      (hdiag j).symm ▸ Real.exp_ne_zero _)
  let : Invertible R := Matrix.invertibleOfIsUnitDet R hRu
  have hRi : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  have hmul := qr_triangular_mul_diagonal hRi hR i
  rw [Matrix.nonsing_inv_mul R hRu, one_apply_eq] at hmul
  have hpos : 0 < R i i := by
    change 0 < ((qrFrame (Γ * Ξ) hG)ᵀ * (Γ * Ξ)) i i
    rw [hdiag]
    exact Real.exp_pos _
  have hn : matrixOpNorm R = matrixOpNorm Γ := by
    change matrixOpNorm (Qᵀ * (Γ * Ξ)) = matrixOpNorm Γ
    rw [← Matrix.mul_assoc, qr_matrixOpNorm_orthogonal_mul_mul Γ hQt hΞ]
  have hni : matrixOpNorm R⁻¹ = matrixOpNorm Γ⁻¹ := by
    rw [hr', qr_matrixOpNorm_orthogonal_mul_mul Γ⁻¹ hΞt hQ]
  rw [← hdiag i, ← hni, ← hn]
  refine ⟨?_, (le_abs_self _).trans (qr_abs_entry_le_matrixOpNorm R i i)⟩
  have hle : 1 ≤ R i i * matrixOpNorm R⁻¹ := by
    rw [hmul, mul_comm (R i i)]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (qr_abs_entry_le_matrixOpNorm R⁻¹ i i)) hpos.le
  have hnpos : 0 < matrixOpNorm R⁻¹ := by
    by_contra! h
    exact (not_le_of_gt zero_lt_one) (hle.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le h))
  exact (inv_le_iff_one_le_mul₀ hnpos).mpr hle

/-- For an absolute determinant of one, the upper bounds on all QR logs also control their
absolute values, by the zero-sum identity. -/
theorem abs_qrLog_le (Γ Ξ : Matrix (Fin d) (Fin d) ℝ)
    (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) (hG : (Γ * Ξ).det ≠ 0)
    (hΓ : |Γ.det| = 1) (i : Fin d) :
    |qrLog (Γ * Ξ) hG i| ≤ ((d : ℝ) - 1) * Real.log (matrixOpNorm Γ) := by
  let L := qrLog (Γ * Ξ) hG
  let M := Real.log (matrixOpNorm Γ)
  have hΞdet : |Ξ.det| = 1 := by
    rw [← Real.norm_eq_abs]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hΞ)
  have hsum : ∑ j, L j = 0 := by
    have hz := qrLog_mem_sumZero (Γ * Ξ) hG (by rw [Matrix.det_mul, abs_mul, hΓ, hΞdet, mul_one])
    exact hz
  have hupper (j : Fin d) : L j ≤ M := by
    have hu := (qrLog_exp_bounds Γ Ξ hΞ hG j).2
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hu)).mpr hu
  have hd : 0 < d := i.isLt.pos
  have hsum_le : (∑ j, L j) ≤ (d : ℝ) * M := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun j _ => hupper j))
  rw [hsum] at hsum_le
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right hsum_le (by exact_mod_cast hd)
  have hs := sum_erase_add univ L (mem_univ i)
  rw [hsum] at hs
  have hrest : (∑ j ∈ univ.erase i, L j) ≤ ((d : ℝ) - 1) * M := by
    have hcard : ((univ.erase i).card : ℝ) = (d : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub hd]
      norm_num
    calc
      _ ≤ ∑ _j ∈ univ.erase i, M := sum_le_sum fun j _ => hupper j
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
  change |L i| ≤ ((d : ℝ) - 1) * M
  apply abs_le.mpr
  constructor
  · linarith only [hs, hrest]
  · by_cases h : d = 1
    · have hEmpty : univ.erase i = ∅ := by
        apply card_eq_zero.mp
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, h]
      rw [hEmpty, sum_empty, zero_add] at hs
      simp only [hs, h, Nat.cast_one, sub_self, zero_mul, le_refl]
    · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      exact (hupper i).trans (le_mul_of_one_le_left hM (by linarith only [hd2]))

/-- QR logs of an everywhere invertible, measurable matrix-valued map are measurable. -/
theorem measurable_qrLog {α : Type*} [MeasurableSpace α] {G : α → Matrix (Fin d) (Fin d) ℝ}
    (hGm : Measurable G) (hG : ∀ a, (G a).det ≠ 0) :
    Measurable (fun a => qrLog (G a) (hG a)) := by
  have hp (k : ℕ) (hk : k ≤ d) :
      Measurable (fun a => ∑ j : Fin k, qrLog (G a) (hG a) (Fin.castLE hk j)) := by
    have hw := Lengths.measurable_wedgeNorm_rpow_mulVec
      (fun j => Pi.single (Fin.castLE hk j) (1 : ℝ)) 1
    simp only [Real.rpow_one, mulVec_single_one] at hw
    convert (Real.measurable_log.comp (hw.comp hGm)) using 1
    funext a
    change _ = Real.log (wedgeNorm (fun j => (G a).col (Fin.castLE hk j)))
    rw [← prefixSum_qrLog_eq_log_wedgeNorm (G a) (hG a) k hk, prefixSum,
      ← qr_prefix_indices hk, sum_map]
    rfl
  refine measurable_pi_iff.mpr fun i => ?_
  have hi : Fin.castLE i.isLt (Fin.last i.val) = i := Fin.ext rfl
  convert (hp (i.val + 1) i.isLt).sub (hp i.val i.isLt.le) using 1
  funext a
  simp only [Pi.sub_apply, Fin.sum_univ_castSucc, Fin.castLE_castSucc, hi, add_sub_cancel_left]

end MatrixChaos
