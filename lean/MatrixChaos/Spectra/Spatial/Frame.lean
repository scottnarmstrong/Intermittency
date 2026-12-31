module

public import MatrixChaos.Spectra.Flow
public import Mathlib.LinearAlgebra.Matrix.Block
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Energy.Bands.Norms

/-! # One band in the QR frames, rescaled

For `G₁ = B G₀` the matrix `O₁ᵗ B O₀` is upper triangular with diagonal `e^{L₁ - L₀}`
(`12-spectra.tex:121`). Conjugation by the diagonal matrices `e^{i z_k - L_k(i) + K τ k}` makes its
diagonal equal to `e^{z_k}` and its other entries small. This replaces the sum over paths in Step 1
of the proof of Lemma 12.7 (`12-spectra.tex:123`). -/

public section

open Matrix Finset

namespace MatrixChaos

variable {d : ℕ}

/-- The band in the QR frames is upper triangular, with the increments of the QR logs on its
diagonal. -/
private theorem spatial_band_triangular {G₀ G₁ B : Matrix (Fin d) (Fin d) ℝ} (h₀ : G₀.det ≠ 0)
    (h₁ : G₁.det ≠ 0) (hB : G₁ = B * G₀) :
    let P := (qrFrame G₁ h₁)ᵀ * B * qrFrame G₀ h₀
    P.IsUpperTriangular ∧ ∀ k, P k k = Real.exp (qrLog G₁ h₁ k - qrLog G₀ h₀ k) := by
  intro P
  obtain ⟨hG₀, hR₀, hr₀⟩ := qrFrame_transpose_mul_spec G₀ h₀
  obtain ⟨-, hR₁, hr₁⟩ := qrFrame_transpose_mul_spec G₁ h₁
  set R₀ := (qrFrame G₀ h₀)ᵀ * G₀ with hR₀def
  have hPR : P * R₀ = (qrFrame G₁ h₁)ᵀ * G₁ := by
    change (qrFrame G₁ h₁)ᵀ * B * qrFrame G₀ h₀ * R₀ = _
    rw [Matrix.mul_assoc _ (qrFrame G₀ h₀), ← hG₀, Matrix.mul_assoc, ← hB]
  have hu : IsUnit R₀.det := by
    rw [det_of_isUpperTriangular hR₀]
    exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun j _ => hr₀ j ▸ Real.exp_ne_zero _)
  let _ : Invertible R₀ := Matrix.invertibleOfIsUnitDet R₀ hu
  have hP : P.IsUpperTriangular := by
    have h : P = (qrFrame G₁ h₁)ᵀ * G₁ * R₀⁻¹ := by
      rw [← hPR, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    rw [h]
    exact hR₁.mul (Matrix.blockTriangular_inv_of_blockTriangular hR₀)
  refine ⟨hP, fun k => ?_⟩
  have h := qr_triangular_mul_diagonal hP hR₀ k
  rw [hPR, hr₁, hr₀] at h
  rw [Real.exp_sub, h, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

/-- The band `B` in the frames `O₁`, `O₀`, conjugated by the diagonal scalings `e^{w_k + κ k}`. -/
noncomputable def spatialStep (κ : ℝ) (w₁ w₀ : Fin d → ℝ) (O₁ O₀ B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  diagonal (fun k => Real.exp (w₁ k + κ * k)) * (O₁ᵀ * B * O₀) *
    diagonal (fun k => Real.exp (-(w₀ k + κ * k)))

/-- The rescaled bands multiply the rescaled matrices in the QR frames. -/
theorem spatialStep_mul {m : ℕ} (κ : ℝ) (w₁ w₀ : Fin d → ℝ)
    {O₁ O₀ B G₀ G₁ : Matrix (Fin d) (Fin d) ℝ} (hO₀ : O₀ ∈ orthogonalGroup (Fin d) ℝ)
    (hB : G₁ = B * G₀) (c : Fin m → Fin d) :
    diagonal (fun k => Real.exp (w₁ k + κ * k)) * (O₁ᵀ * G₁).submatrix id c =
      spatialStep κ w₁ w₀ O₁ O₀ B *
        (diagonal (fun k => Real.exp (w₀ k + κ * k)) * (O₀ᵀ * G₀).submatrix id c) := by
  have hd : diagonal (fun k : Fin d => Real.exp (-(w₀ k + κ * k))) *
      diagonal (fun k => Real.exp (w₀ k + κ * k)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h (A : Matrix (Fin d) (Fin d) ℝ) :
      A.submatrix id c = A * (1 : Matrix _ _ ℝ).submatrix id c := by
    ext i j
    simp [Matrix.mul_apply, one_apply]
  have hO := (mem_orthogonalGroup_iff (Fin d) ℝ).1 hO₀
  rw [h, h (O₀ᵀ * G₀), spatialStep, Matrix.mul_assoc (_ * _), ← Matrix.mul_assoc (diagonal _)
    (diagonal _), hd, Matrix.one_mul, hB]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc O₀ O₀ᵀ, hO, Matrix.one_mul]

private theorem spatialStep_apply (κ : ℝ) (w₁ w₀ : Fin d → ℝ)
    (O₁ O₀ B : Matrix (Fin d) (Fin d) ℝ) (k l : Fin d) :
    spatialStep κ w₁ w₀ O₁ O₀ B k l =
      Real.exp (w₁ k - w₀ l + κ * ((k : ℝ) - l)) * (O₁ᵀ * B * O₀) k l := by
  rw [spatialStep, mul_diagonal, diagonal_mul, mul_right_comm, ← Real.exp_add]
  ring_nf

/-- The rescaled band is linear in the band. -/
theorem spatialStep_sub (κ : ℝ) (w₁ w₀ : Fin d → ℝ)
    (O₁ O₀ B B' : Matrix (Fin d) (Fin d) ℝ) :
    spatialStep κ w₁ w₀ O₁ O₀ B' - spatialStep κ w₁ w₀ O₁ O₀ B =
      spatialStep κ w₁ w₀ O₁ O₀ (B' - B) := by
  simp only [spatialStep, Matrix.mul_sub, Matrix.sub_mul]

/-- The crude entry bound for a rescaled band. -/
private theorem abs_spatialStep_le {κ τ : ℝ} {w₁ w₀ : Fin d → ℝ}
    {O₁ O₀ : Matrix (Fin d) (Fin d) ℝ} (hO₁ : O₁ ∈ orthogonalGroup (Fin d) ℝ)
    (hO₀ : O₀ ∈ orthogonalGroup (Fin d) ℝ) (hw₁ : ∀ k, |w₁ k| ≤ τ) (hw₀ : ∀ k, |w₀ k| ≤ τ)
    (B : Matrix (Fin d) (Fin d) ℝ) (k l : Fin d) :
    |spatialStep κ w₁ w₀ O₁ O₀ B k l| ≤
      Real.exp (2 * τ + κ * ((k : ℝ) - l)) * matrixOpNorm B := by
  rw [spatialStep_apply, abs_mul, abs_of_pos (Real.exp_pos _),
    ← qr_matrixOpNorm_orthogonal_mul_mul B (transpose_mem_unitaryGroup_iff.mpr hO₁) hO₀]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (qr_abs_entry_le_matrixOpNorm _ k l)
    (abs_nonneg _) (Real.exp_pos _).le
  linarith [(abs_le.mp (hw₁ k)).2, (abs_le.mp (hw₀ l)).1]

/-- The entries of a rescaled perturbation, for `κ ≥ 0`. -/
theorem abs_spatialStep_le_of_nonneg {κ τ : ℝ} (hκ : 0 ≤ κ) {w₁ w₀ : Fin d → ℝ}
    {O₁ O₀ : Matrix (Fin d) (Fin d) ℝ} (hO₁ : O₁ ∈ orthogonalGroup (Fin d) ℝ)
    (hO₀ : O₀ ∈ orthogonalGroup (Fin d) ℝ) (hw₁ : ∀ k, |w₁ k| ≤ τ) (hw₀ : ∀ k, |w₀ k| ≤ τ)
    (B : Matrix (Fin d) (Fin d) ℝ) (k l : Fin d) :
    |spatialStep κ w₁ w₀ O₁ O₀ B k l| ≤ Real.exp (2 * τ + κ * d) * matrixOpNorm B := by
  refine (abs_spatialStep_le hO₁ hO₀ hw₁ hw₀ B k l).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hk : (k : ℝ) ≤ d := by exact_mod_cast k.isLt.le
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  gcongr
  linarith

/-- The rescaled band is `diag(e^{z_k})` up to entries of size `e^{3τ - κ}`, and `z_k ≤ 3τ`. -/
theorem spatialStep_near_diagonal {κ τ : ℝ} (hκ : 0 ≤ κ) {G₀ G₁ B : Matrix (Fin d) (Fin d) ℝ}
    (h₀ : G₀.det ≠ 0) (h₁ : G₁.det ≠ 0) (hB : G₁ = B * G₀) {w₁ w₀ z : Fin d → ℝ}
    (hw₁ : ∀ k, |w₁ k| ≤ τ) (hw₀ : ∀ k, |w₀ k| ≤ τ)
    (hz : ∀ k, w₁ k - w₀ k + (qrLog G₁ h₁ k - qrLog G₀ h₀ k) = z k)
    (hBn : matrixOpNorm B ≤ Real.exp τ) :
    (∀ k l, |spatialStep κ w₁ w₀ (qrFrame G₁ h₁) (qrFrame G₀ h₀) B k l -
      diagonal (fun j => Real.exp (z j)) k l| ≤ Real.exp (3 * τ - κ)) ∧
      ∀ k, Real.exp (z k) ≤ Real.exp (3 * τ) := by
  obtain ⟨hP, hp⟩ := spatial_band_triangular h₀ h₁ hB
  have hO₁ := qrFrame_mem_orthogonalGroup G₁ h₁
  have hO₀ := qrFrame_mem_orthogonalGroup G₀ h₀
  have hd (k : Fin d) : spatialStep κ w₁ w₀ (qrFrame G₁ h₁) (qrFrame G₀ h₀) B k k =
      Real.exp (z k) := by
    rw [spatialStep_apply, hp, sub_self, mul_zero, add_zero, ← Real.exp_add, hz]
  have hb (k l : Fin d) := (abs_spatialStep_le (κ := κ) hO₁ hO₀ hw₁ hw₀ B k l).trans
    (mul_le_mul_of_nonneg_left hBn (Real.exp_pos _).le)
  simp only [← Real.exp_add] at hb
  refine ⟨fun k l => ?_, fun k => ?_⟩
  · rcases lt_trichotomy k l with h | rfl | h
    · rw [diagonal_apply_ne _ h.ne, sub_zero]
      refine (hb k l).trans (Real.exp_le_exp.mpr ?_)
      have hkl : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
      nlinarith only [hkl, hκ]
    · rw [diagonal_apply_eq, hd, sub_self, abs_zero]
      exact (Real.exp_pos _).le
    · rw [diagonal_apply_ne _ h.ne', sub_zero, spatialStep_apply,
        show ((qrFrame G₁ h₁)ᵀ * B * qrFrame G₀ h₀) k l = 0 from hP h, mul_zero, abs_zero]
      exact (Real.exp_pos _).le
  · have h := hb k k
    rw [hd, abs_of_pos (Real.exp_pos _)] at h
    refine h.trans_eq (congrArg Real.exp ?_)
    ring

/-- The operator norm is bounded by the largest entry. -/
theorem spatial_exists_matrixOpNorm_le (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ), 0 ≤ c → (∀ k l, |A k l| ≤ c) →
      matrixOpNorm A ≤ C * c := by
  obtain ⟨C, hC, h⟩ := Energy.bands_exists_opNorm_le (d := d)
  refine ⟨C * d + 1, by positivity, fun A c hc hA => (h A).trans ?_⟩
  have hf : frobNorm A ≤ d * c := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc frob A A = ∑ k, ∑ l, A k l ^ 2 := by
          rw [sum_comm]
          simp [frob, sq, trace, Matrix.mul_apply]
      _ ≤ ∑ _k : Fin d, ∑ _l : Fin d, c ^ 2 :=
        sum_le_sum fun k _ => sum_le_sum fun l _ => sq_le_sq' (abs_le.mp (hA k l)).1
          (abs_le.mp (hA k l)).2
      _ = _ := by simp; ring
  nlinarith

end MatrixChaos
