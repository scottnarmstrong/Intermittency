module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.MeasurableSpace
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! # The square root of a positive definite matrix is Lipschitz on `{A ≥ ε}`

`sections/06-pf-brownian.tex:47`, localization at `{n⁻¹ ≤ P ≤ n}`. For `A, B ≥ ε·1` the roots
`a = √A`, `b = √B` are `≥ √ε·1` and `E = a - b` solves the Sylvester equation `A - B = aE + Eb`, so
`2√ε |E|_F² ≤ ⟨E, A - B⟩ ≤ |E|_F |A - B|_F`.
-/

public section
open Matrix MeasureTheory
open scoped MatrixOrder

namespace MatrixChaos
variable {d : ℕ}

private theorem gramSqrt_frob_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frob A B ≤ frobNorm A * frobNorm B := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simp only [Fintype.sum_prod_type] at h
  rw [frob_eq_sum_entries]
  convert h using 2 <;> simp only [frobNorm, frob_eq_sum_entries, pow_two]

/-- `√ε · 1 ≤ √A` when `ε · 1 ≤ A`. -/
theorem gramSqrt_le_sqrt {A : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ε • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A) :
    Real.sqrt ε • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ CFC.sqrt A := by
  have hA0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ A :=
    (smul_nonneg hε zero_le_one).trans hA
  have h1 : ∀ x ∈ spectrum ℝ A, ε ≤ x :=
    (algebraMap_le_iff_le_spectrum (R := ℝ) (p := IsSelfAdjoint) (a := A) hA0.isSelfAdjoint).1
      (by simpa [Algebra.algebraMap_eq_smul_one] using hA)
  have e : CFC.sqrt A = cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_real_sqrt A hA0, cfcₙ_eq_cfc]
  have hsa : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  have := (algebraMap_le_iff_le_spectrum (R := ℝ) (p := IsSelfAdjoint) (r := Real.sqrt ε)
    (a := CFC.sqrt A) hsa).2 (fun x hx => by
      rw [e, cfc_map_spectrum Real.sqrt A hA0.isSelfAdjoint Real.continuous_sqrt.continuousOn] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact Real.sqrt_le_sqrt (h1 y hy))
  simpa [Algebra.algebraMap_eq_smul_one] using this

private theorem gramSqrt_frob_self (E : Matrix (Fin d) (Fin d) ℝ) : frob E E = frobNorm E ^ 2 := by
  rw [frobNorm_sq_eq_sum_entries, frob_eq_sum_entries]
  simp only [pow_two]

private theorem gramSqrt_symm (A : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  have := (CFC.sqrt_nonneg A).isSelfAdjoint
  rwa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

private theorem gramSqrt_trace_ge {a E : Matrix (Fin d) (Fin d) ℝ} {s : ℝ} (hs : s • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ a)
    (hE : Eᵀ = E) : s * frobNorm E ^ 2 ≤ (E * a * E).trace := by
  have h := ((Matrix.le_iff.1 hs).conjTranspose_mul_mul_same E).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, hE] at h
  simp only [mul_sub, sub_mul, trace_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one, trace_smul,
    smul_eq_mul, mul_assoc] at h
  rw [← gramSqrt_frob_self]
  simp only [frob, hE, mul_assoc]
  linarith

/-- **The square root is Lipschitz on `{A ≥ ε}`:** `2 √ε |√A - √B|_F ≤ |A - B|_F`. -/
theorem gramSqrt_lipschitz {A B : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε)
    (hA : ε • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A) (hB : ε • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B) :
    2 * Real.sqrt ε * frobNorm (CFC.sqrt A - CFC.sqrt B) ≤ frobNorm (A - B) := by
  have hA0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ A := (smul_nonneg hε.le zero_le_one).trans hA
  have hB0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ B := (smul_nonneg hε.le zero_le_one).trans hB
  set a := CFC.sqrt A with ha
  set b := CFC.sqrt B with hb
  have haa : a * a = A := CFC.sqrt_mul_sqrt_self A hA0
  have hbb : b * b = B := CFC.sqrt_mul_sqrt_self B hB0
  have hE : (a - b)ᵀ = a - b := by rw [transpose_sub, gramSqrt_symm A, gramSqrt_symm B]
  have hD : A - B = a * (a - b) + (a - b) * b := by
    rw [← haa, ← hbb, mul_sub, sub_mul]; abel
  have h1 := gramSqrt_trace_ge (gramSqrt_le_sqrt hε.le hA) hE
  have h2 := gramSqrt_trace_ge (gramSqrt_le_sqrt hε.le hB) hE
  have h3 : frob (a - b) (A - B) = ((a - b) * a * (a - b)).trace + ((a - b) * b * (a - b)).trace := by
    rw [hD, frob, hE, mul_add, trace_add, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_assoc (a - b) b (a - b), trace_mul_comm (a - b) (b * (a - b)), mul_assoc b]
    exact trace_mul_comm _ _
  have h4 := gramSqrt_frob_le (a - b) (A - B)
  have h5 : 2 * Real.sqrt ε * frobNorm (a - b) ^ 2 ≤ frobNorm (a - b) * frobNorm (A - B) := by
    linarith
  rcases (frobNorm_nonneg (a - b)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact frobNorm_nonneg _
  · exact le_of_mul_le_mul_left (by nlinarith) h0

/-- `|√A|_F² = tr A ≤ d |A|_F`. -/
theorem gramSqrt_frobNorm_sq_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ A) :
    frobNorm (CFC.sqrt A) ^ 2 ≤ d * frobNorm A := by
  rw [← gramSqrt_frob_self, frob, gramSqrt_symm, CFC.sqrt_mul_sqrt_self A hA, Matrix.trace]
  calc ∑ i, A.diag i ≤ ∑ _i : Fin d, frobNorm A :=
        Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_apply_le_frobNorm A i i)
    _ = _ := by simp

/-- On `{n⁻¹ ≤ A, B}` the square root is Lipschitz with `|√A - √B|_F² ≤ (n/4) |A - B|_F²`. -/
theorem gramSqrt_sq_sub_le {A B : Matrix (Fin d) (Fin d) ℝ} {n : ℝ} (hn : 0 < n)
    (hA : n⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A) (hB : n⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B) :
    frobNorm (CFC.sqrt A - CFC.sqrt B) ^ 2 ≤ n / 4 * frobNorm (A - B) ^ 2 := by
  have h := gramSqrt_lipschitz (inv_pos.2 hn) hA hB
  have h0 := frobNorm_nonneg (CFC.sqrt A - CFC.sqrt B)
  have h1 := pow_le_pow_left₀ (by positivity) h 2
  have h2 : (2 * Real.sqrt n⁻¹ * frobNorm (CFC.sqrt A - CFC.sqrt B)) ^ 2 =
      4 * n⁻¹ * frobNorm (CFC.sqrt A - CFC.sqrt B) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.2 hn.le)]; ring
  rw [h2] at h1
  have : n * (4 * n⁻¹) = 4 := by field_simp
  nlinarith [sq_nonneg (frobNorm (CFC.sqrt A - CFC.sqrt B))]

open scoped Matrix.Norms.L2Operator in
/-- The square root of a measurable random matrix is measurable (for the same σ-algebra). -/
theorem gramSqrt_measurable {Ω : Type*} {m : MeasurableSpace Ω} {R : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hR : Measurable[m] R) : Measurable[m] fun ω => CFC.sqrt (R ω) :=
  CFC.measurable_sqrt.comp hR

end MatrixChaos
