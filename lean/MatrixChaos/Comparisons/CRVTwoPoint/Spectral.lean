module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Quadratic forms and exponentials of symmetric matrices

Eigenvector expansion of a real symmetric matrix and of its exponential, and the behaviour of the
quadratic form `w · M w` near its maximum, for a general symmetric matrix and for one which is
close to `A u uᵀ + t Id`. -/

public section

open Matrix

namespace MatrixChaos.Comparisons

variable {d : ℕ}

/-- Spectral decomposition of a symmetric matrix and of its exponential: `b` is an orthonormal
basis of eigenvectors, `l` the eigenvalues, and `l i₀` the largest one, which bounds the quadratic
form. -/
theorem exists_crvEigen (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M) :
    ∃ (b : Fin d → Fin d → ℝ) (l : Fin d → ℝ) (i₀ : Fin d),
      (∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) ∧ (∀ i, M *ᵥ b i = l i • b i) ∧
      (∀ i, l i ≤ l i₀) ∧
      (∀ w, w ⬝ᵥ M *ᵥ w ≤ l i₀ * (w ⬝ᵥ w)) ∧
      ∀ j k, NormedSpace.exp M j k = ∑ i, Real.exp (l i) * (b i j * b i k) := by
  have hH : M.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  let U : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  have hU1 : Uᵀ * U = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU2 : U * Uᵀ = 1 := mul_eq_one_comm.1 hU1
  have hinv : U⁻¹ = Uᵀ := inv_eq_right_inv hU2
  have hunit : IsUnit U := IsUnit.of_mul_eq_one _ hU2
  have hspec : M = U * diagonal hH.eigenvalues * U⁻¹ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [hinv]
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      U] using h
  have hentry (c : Fin d → ℝ) (j k : Fin d) :
      (U * diagonal c * U⁻¹) j k = ∑ i, c i * (Uᵀ i j * Uᵀ i k) := by
    rw [hinv, mul_apply]
    exact Finset.sum_congr rfl fun i _ => by simp only [mul_diagonal, transpose_apply]; ring
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max hH.eigenvalues
  refine ⟨fun i => Uᵀ i, hH.eigenvalues, i₀, fun i j => ?_, fun i => ?_, hi₀, fun w => ?_,
    fun j k => ?_⟩
  · have h := congrFun (congrFun hU1 i) j
    rwa [mul_apply, one_apply] at h
  · exact hH.mulVec_eigenvectorBasis i
  · have hquad (c : Fin d → ℝ) :
        w ⬝ᵥ (U * diagonal c * U⁻¹) *ᵥ w = ∑ i, c i * (Uᵀ *ᵥ w) i ^ 2 := by
      rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    have h1 : w ⬝ᵥ w = ∑ i, (Uᵀ *ᵥ w) i ^ 2 := by
      have h := hquad fun _ => 1
      rw [diagonal_one, mul_one, hinv, hU2, one_mulVec] at h
      simpa using h
    have h2 := hquad hH.eigenvalues
    rw [← hspec] at h2
    rw [h2, h1, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₀ i) (sq_nonneg _)
  · conv_lhs => rw [hspec, exp_conj _ _ hunit, exp_diagonal]
    rw [hentry]
    simp only [Pi.coe_exp, Real.exp_eq_exp_ℝ]

/-- The symmetric bilinear form of a symmetric matrix. -/
private theorem dot_mulVec_comm {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M) (x y : Fin d → ℝ) :
    x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- Splitting a unit vector along a unit eigenvector `p`. -/
private theorem quad_split {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M) {p w : Fin d → ℝ} {m : ℝ}
    (hp : p ⬝ᵥ p = 1) (hMp : M *ᵥ p = m • p) (hw : w ⬝ᵥ w = 1) :
    ∃ z : Fin d → ℝ, z ⬝ᵥ z = 1 - (w ⬝ᵥ p) ^ 2 ∧ z ⬝ᵥ p = 0 ∧
      m - w ⬝ᵥ M *ᵥ w = m * (z ⬝ᵥ z) - z ⬝ᵥ M *ᵥ z ∧ w = (w ⬝ᵥ p) • p + z := by
  have hpw : p ⬝ᵥ w = w ⬝ᵥ p := dotProduct_comm _ _
  have hpM : p ⬝ᵥ M *ᵥ w = m * (w ⬝ᵥ p) := by
    rw [dot_mulVec_comm hM, hMp, dotProduct_smul, smul_eq_mul]
  refine ⟨w - (w ⬝ᵥ p) • p, ?_, ?_, ?_, by abel⟩
  · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hp, hw, hpw,
      smul_eq_mul]
    ring
  · simp only [sub_dotProduct, smul_dotProduct, hp, smul_eq_mul, mul_one, sub_self]
  · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, mulVec_sub,
      mulVec_smul, hMp, hpM, hp, hw, hpw, smul_eq_mul]
    ring

/-- A symmetric matrix with quadratic form at most `D`: below its value `m` at a unit
eigenvector `p`, the form decreases at most by `2 D (1 - (w · p)²)`. -/
theorem crvQuad_ge {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M) {D : ℝ}
    (hD : ∀ w : Fin d → ℝ, |w ⬝ᵥ M *ᵥ w| ≤ D * (w ⬝ᵥ w)) {p : Fin d → ℝ} {m : ℝ}
    (hp : p ⬝ᵥ p = 1) (hMp : M *ᵥ p = m • p) {w : Fin d → ℝ} (hw : w ⬝ᵥ w = 1) :
    m - w ⬝ᵥ M *ᵥ w ≤ 2 * D * (1 - (w ⬝ᵥ p) ^ 2) := by
  obtain ⟨z, hz, -, he, -⟩ := quad_split hM hp hMp hw
  have hm : m ≤ D := by
    have h := (le_abs_self _).trans (hD p)
    rwa [hMp, dotProduct_smul, hp, smul_eq_mul, mul_one, mul_one] at h
  have h0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 := neg_le_of_abs_le (hD z)
  have h2 := mul_le_mul_of_nonneg_right hm h0
  rw [he, ← hz]
  linarith

section Perturbation

variable {M : Matrix (Fin d) (Fin d) ℝ} {A t η : ℝ} {u : Fin d → ℝ} {p : Fin d → ℝ} {m : ℝ}

/-- For a matrix close to `A u uᵀ + t Id`, a unit eigenvector `p` of the largest eigenvalue is
close to `± u`. -/
theorem crvQuad_top (hu : u ⬝ᵥ u = 1) (hA : 0 < A)
    (hE : ∀ w : Fin d → ℝ, |w ⬝ᵥ M *ᵥ w - A * (w ⬝ᵥ u) ^ 2 - t * (w ⬝ᵥ w)| ≤ η * (w ⬝ᵥ w))
    (hp : p ⬝ᵥ p = 1) (hMp : M *ᵥ p = m • p) (hmax : u ⬝ᵥ M *ᵥ u ≤ m) :
    A * (1 - (p ⬝ᵥ u) ^ 2) ≤ 2 * η ∧ |m - t - A| ≤ η := by
  have h1 := abs_le.1 (hE u)
  have h2 := abs_le.1 (hE p)
  rw [hu] at h1
  rw [hMp, dotProduct_smul, hp, smul_eq_mul] at h2
  have h3 : A * (p ⬝ᵥ u) ^ 2 ≤ A := by
    refine mul_le_of_le_one_right hA.le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p u
    have e (x : Fin d → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp only [dotProduct, sq]
    rw [e, e, hp, hu] at h
    simpa [dotProduct] using h
  refine ⟨by linarith [h1.1, h2.2], abs_le.2 ⟨by linarith [h1.1], by linarith [h2.2]⟩⟩

/-- For a matrix close to `A u uᵀ + t Id` with top eigenvector `p`, the quadratic form is close
to `m - A (1 - (w · p)²)`. -/
theorem crvQuad_near (hM : Mᵀ = M) (hu : u ⬝ᵥ u = 1) (hA : 0 < A)
    (hE : ∀ w : Fin d → ℝ, |w ⬝ᵥ M *ᵥ w - A * (w ⬝ᵥ u) ^ 2 - t * (w ⬝ᵥ w)| ≤ η * (w ⬝ᵥ w))
    (hp : p ⬝ᵥ p = 1) (hMp : M *ᵥ p = m • p) (hmax : u ⬝ᵥ M *ᵥ u ≤ m)
    {w : Fin d → ℝ} (hw : w ⬝ᵥ w = 1) :
    |m - w ⬝ᵥ M *ᵥ w - A * (1 - (w ⬝ᵥ p) ^ 2)| ≤ 4 * η * (1 - (w ⬝ᵥ p) ^ 2) := by
  obtain ⟨h1, h2⟩ := crvQuad_top hu hA hE hp hMp hmax
  obtain ⟨z, hz, hzp, he, -⟩ := quad_split hM hp hMp hw
  have h0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hzu : (z ⬝ᵥ u) ^ 2 ≤ (z ⬝ᵥ z) * (1 - (p ⬝ᵥ u) ^ 2) := by
    have e (x : Fin d → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp only [dotProduct, sq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (u - (p ⬝ᵥ u) • p)
    rw [e, e] at h
    have h3 : ∑ i, z i * (u - (p ⬝ᵥ u) • p) i = z ⬝ᵥ u := by
      change z ⬝ᵥ (u - (p ⬝ᵥ u) • p) = _
      rw [dotProduct_sub, dotProduct_smul, hzp, smul_zero, sub_zero]
    have h4 : (u - (p ⬝ᵥ u) • p) ⬝ᵥ (u - (p ⬝ᵥ u) • p) = 1 - (p ⬝ᵥ u) ^ 2 := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hp, hu,
        dotProduct_comm u p, smul_eq_mul]
      ring
    rwa [h3, h4] at h
  have h5 : A * (z ⬝ᵥ u) ^ 2 ≤ 2 * η * (z ⬝ᵥ z) := by
    have h6 := mul_le_mul_of_nonneg_left hzu hA.le
    have h7 := mul_le_mul_of_nonneg_right h1 h0
    calc _ ≤ _ := h6
      _ = A * (1 - (p ⬝ᵥ u) ^ 2) * (z ⬝ᵥ z) := by ring
      _ ≤ _ := h7
  have h6 : 0 ≤ A * (z ⬝ᵥ u) ^ 2 := by positivity
  have h7 := abs_le.1 (hE z)
  have h8 := mul_le_mul_of_nonneg_right (abs_le.1 h2).1 h0
  have h9 := mul_le_mul_of_nonneg_right (abs_le.1 h2).2 h0
  rw [he, ← hz]
  have h10 : (m - t - A) * (z ⬝ᵥ z) = m * (z ⬝ᵥ z) - t * (z ⬝ᵥ z) - A * (z ⬝ᵥ z) := by ring
  rw [h10] at h8 h9
  exact abs_le.2 ⟨by linarith [h7.2], by linarith [h7.1]⟩

end Perturbation

end MatrixChaos.Comparisons
