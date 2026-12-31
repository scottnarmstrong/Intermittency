module

public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
import MatrixChaos.Lengths.Gen.VolumeBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! # Changes of frames in Gram determinants -/

public section

open Matrix

namespace MatrixChaos.Lengths

variable {d k : ℕ}

private theorem gram_eq_one {E : Matrix (Fin d) (Fin k) ℝ}
    (hE : ∀ a b, E.col a ⬝ᵥ E.col b = if a = b then 1 else 0) : Eᵀ * E = 1 := by
  ext a b
  rw [Matrix.one_apply]
  exact hE a b


/-- Every orthonormal frame extends to the columns of an orthogonal matrix. -/
private theorem exists_orthogonal_extend_frame (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    ∃ R : Matrix (Fin d) (Fin d) ℝ, R ∈ orthogonalGroup (Fin d) ℝ ∧
      ∀ a : Fin k, R.col (Fin.castLE hkd a) = e a := by
  classical
  let j := Fin.castLE hkd
  have hj : Function.Injective j := Fin.castLE_injective hkd
  let v : Fin k → EuclideanSpace ℝ (Fin d) := fun a => WithLp.toLp 2 (e a)
  have hv : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.mpr fun a b => ?_
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, v, WithLp.ofLp_toLp,
      dotProduct_comm] using he a b
  let w := Function.extend j v (fun _ => 0)
  have hw (a : Fin k) : w (j a) = v a := hj.extend_apply _ _ _
  have hor : Orthonormal ℝ ((Set.range j).domRestrict w) := by
    let j' := Equiv.ofInjective j hj
    have heq : v ∘ j'.symm = (Set.range j).domRestrict w := by
      funext a
      change v (j'.symm a) = w a.val
      rw [← hw, show j (j'.symm a) = a.val from congrArg Subtype.val (j'.apply_symm_apply a)]
    rw [← heq]
    exact hv.comp j'.symm j'.symm.injective
  obtain ⟨b, hb⟩ := hor.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d))
  let R : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i a => b a i
  have hR : Rᵀ * R = 1 := gram_eq_one fun a c => by
    change (b a).ofLp ⬝ᵥ (b c).ofLp = _
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using orthonormal_iff_ite.mp b.orthonormal a c
  refine ⟨R, (mem_orthogonalGroup_iff' (Fin d) ℝ).2 hR, fun a => ?_⟩
  have h := (hb (j a) ⟨a, rfl⟩).trans (hw a)
  exact congrArg (WithLp.ofLp (p := 2)) h

/-- An orthogonal matrix carries any given orthonormal frame to another. -/
theorem exists_orthogonal_mulVec_frame (hkd : k ≤ d) {e v : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0)
    (hv : ∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) :
    ∃ R : Matrix (Fin d) (Fin d) ℝ, R ∈ orthogonalGroup (Fin d) ℝ ∧
      ∀ a, R *ᵥ e a = v a := by
  classical
  obtain ⟨E, hE, hEc⟩ := exists_orthogonal_extend_frame hkd he
  obtain ⟨V, hV, hVc⟩ := exists_orthogonal_extend_frame hkd hv
  have hEt : Eᵀ * E = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hE
  refine ⟨V * Eᵀ, (mem_orthogonalGroup_iff (Fin d) ℝ).2 ?_, fun a => ?_⟩
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc V, ← Matrix.mul_assoc Eᵀ E,
      hEt, Matrix.one_mul]
    exact (mem_orthogonalGroup_iff (Fin d) ℝ).1 hV
  · rw [← hEc, ← mulVec_single_one, mulVec_mulVec, Matrix.mul_assoc, hEt,
      Matrix.mul_one, mulVec_single_one, hVc]

/-- Orthogonal transformations preserve the Gram volume. -/
theorem wedgeNorm_orthogonal_mulVec (v : Fin k → Fin d → ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ orthogonalGroup (Fin d) ℝ) :
    wedgeNorm (fun a => R *ᵥ v a) = wedgeNorm v := by
  unfold wedgeNorm
  congr 2
  ext a b
  change (R *ᵥ v a) ⬝ᵥ (R *ᵥ v b) = v a ⬝ᵥ v b
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec,
    (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR, one_mulVec, dotProduct_comm]

/-- Changing the column coordinates scales the Gram volume by the absolute determinant. -/
private theorem wedgeNorm_cols_mul (X : Matrix (Fin d) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) :
    wedgeNorm (X * C).col = wedgeNorm X.col * |C.det| := by
  classical
  change Real.sqrt (((X * C)ᵀ * (X * C)).det) = Real.sqrt ((Xᵀ * X).det) * |C.det|
  rw [transpose_mul, Matrix.mul_assoc Cᵀ, ← Matrix.mul_assoc Xᵀ, Matrix.det_mul,
    Matrix.det_mul, det_transpose, show C.det * ((Xᵀ * X).det * C.det) =
      C.det ^ 2 * (Xᵀ * X).det by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]

/-- The image of an orthonormal frame under an invertible matrix has positive Gram volume. -/
theorem wedgeNorm_mulVec_pos {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det)
    {e : Fin k → Fin d → ℝ} (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    0 < wedgeNorm (fun a => M *ᵥ e a) := by
  by_contra! h
  have hb := (wedgeNorm_mulVec_bounds M e he).2 hM
  exact not_lt_of_ge hb ((mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg (Real.sqrt_nonneg _) _) h).trans_lt zero_lt_one)

/-- The image of a frame under an invertible matrix can be orthonormalized.
The ratio of volumes under any further transformation is the volume of the transformed
orthonormal frame. -/
theorem exists_frame_wedgeNorm_mul (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det)
    {e : Fin k → Fin d → ℝ} (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    ∃ v : Fin k → Fin d → ℝ, (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) ∧
      ∀ A : Matrix (Fin d) (Fin d) ℝ,
        wedgeNorm (fun a => (A * M) *ᵥ e a) =
          wedgeNorm (fun a => A *ᵥ v a) * wedgeNorm (fun a => M *ᵥ e a) := by
  classical
  let E : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i a => e a i
  have hE : Eᵀ * E = 1 := gram_eq_one he
  let X := M * E
  let K := Xᵀ * X
  have hKs : K.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hK : K.PosDef := (hKs.posDef_iff_det_ne_zero).2 fun hz => by
    have hp := wedgeNorm_mulVec_pos hM he
    change 0 < Real.sqrt K.det at hp
    rw [hz, Real.sqrt_zero] at hp
    exact (lt_irrefl 0) hp
  let U := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let D := diagonal fun i => Real.sqrt (hK.isHermitian.eigenvalues i)
  let J := D * Uᵀ
  have hJ : Jᵀ * J = K := by
    have hd : D * D = diagonal hK.isHermitian.eigenvalues := by
      dsimp only [D]
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      exact Real.mul_self_sqrt (hK.eigenvalues_pos i).le
    rw [show K = U * diagonal hK.isHermitian.eigenvalues * Uᵀ by
      simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp, U]
        using hK.isHermitian.spectral_theorem]
    simp only [J, transpose_mul, transpose_transpose, D, diagonal_transpose]
    change (U * D) * (D * Uᵀ) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hd, ← Matrix.mul_assoc]
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr fun h => by
    have hh := hK.det_pos
    rw [← hJ, Matrix.det_mul, det_transpose, h, mul_zero] at hh
    exact (lt_irrefl 0) hh
  let V := X * J⁻¹
  have hV : Vᵀ * V = 1 := by
    simp only [V, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᵀ, show Xᵀ * X = K from rfl, ← hJ, Matrix.mul_assoc Jᵀ,
      mul_nonsing_inv _ hJu, Matrix.mul_one, ← transpose_mul, mul_nonsing_inv _ hJu, transpose_one]
  have hX : V * J = X := by
    rw [show V = X * J⁻¹ from rfl, Matrix.mul_assoc, nonsing_inv_mul _ hJu, Matrix.mul_one]
  have hv (a b : Fin k) : V.col a ⬝ᵥ V.col b = if a = b then 1 else 0 := by
    change (Vᵀ * V) a b = _
    rw [hV, Matrix.one_apply]
  have hW : wedgeNorm V.col = 1 := by
    change Real.sqrt ((Vᵀ * V).det) = _
    rw [hV, Matrix.det_one, Real.sqrt_one]
  refine ⟨V.col, hv, fun A => ?_⟩
  change wedgeNorm ((A * M) * E).col = wedgeNorm (A * V).col * wedgeNorm X.col
  rw [Matrix.mul_assoc, show M * E = X from rfl, ← hX, ← Matrix.mul_assoc,
    wedgeNorm_cols_mul, wedgeNorm_cols_mul V J, hW, one_mul]

end MatrixChaos.Lengths
