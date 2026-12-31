module

public import Homogenization.Ambient.ScalarMatrix
public import AnomalousScaling.Ext.Statements.GeometricNorm
public import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
import Algsuperdiff.Section3.Provider.ErrorComparison.Monotonicity
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper

/-!
# The coarse-grained ellipticity constants for general exponents

The displays (2.58) and (2.63) of ABK26, which Lemma 5.2(j) cites, for general exponents and every
family of uniformly elliptic coefficients on the triadic cubes.

* (2.58): `LambdaSq_finite_le_of_le` and `lambdaSq_finite_inv_le_of_le`;
* (2.63): `half_homogenizationErrorOnCube_sq_le_max` and
  `max_ellipticity_le_homogenizationErrorOnCube`, for `q ∈ [2, ∞]`.

The library has (2.58) for `(q, p) = (1, 2)` and (2.63) for `q = 2`.
-/

public section

open Homogenization hiding MultiscaleExponent scaleResponseAtScale HomogenizationErrorOnCube
  HomogenizationError geometricWeight geometricDiscount normalizedBlockResponseMax
  maxDescendantNormalizedBlockResponseAtScale normalizedBlockResponseMax_nonneg LambdaSq lambdaSq
  scaleResponseAtScale_infinity_eq LambdaSqFinite lambdaSqFinite LambdaSqInfinity lambdaSqInfinity
open Homogenization.Book.Ch02 Algsuperdiff.Section3.Provider.ErrorComparison

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem sub_le_scale (Q : TriadicCube d) (l : ℕ) : Q.scale - (l : ℤ) ≤ Q.scale :=
  sub_le_self _ (by positivity)

omit [NeZero d] in
private theorem LambdaSq_finite_eq (Q : TriadicCube d) (F : TriadicCoeffFamily d) (s q : ℝ) :
    LambdaSq Q s (.finite q) F = geometricNorm (2 * s) (.finite (q / 2))
      fun l : ℕ ↦ maxDescendantBMatrixNormAtScale Q (Q.scale - l) F := by
  rw [geometricNorm_finite, one_div_div]
  simp only [geometricWeight, geometricDiscount, LambdaSq_finite, LambdaSqFinite,
    Real.rpow_eq_pow, show -(2 * s) * (q / 2) = -s * q by ring]

omit [NeZero d] in
private theorem lambdaSq_finite_inv_eq (Q : TriadicCube d) (F : TriadicCoeffFamily d) {s q : ℝ}
    (h0 : 0 ≤ ∑' n : ℕ, geometricWeight s q n *
      (maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) F) ^ (q / 2)) :
    (lambdaSq Q s (.finite q) F)⁻¹ = geometricNorm (2 * s) (.finite (q / 2))
      fun l : ℕ ↦ maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - l) F := by
  rw [geometricNorm_finite, one_div_div]
  simp only [geometricWeight, geometricDiscount, Real.rpow_eq_pow] at h0
  simp only [geometricWeight, geometricDiscount, lambdaSq_finite, lambdaSqFinite,
    Real.rpow_eq_pow, show -(2 * s) * (q / 2) = -s * q by ring]
  rw [Real.rpow_neg h0, inv_inv]

omit [NeZero d] in
private theorem LambdaSq_infinity_eq (Q : TriadicCube d) (F : TriadicCoeffFamily d) (s : ℝ) :
    LambdaSq Q s .infinity F = geometricNorm (2 * s) .infinity
      fun l : ℕ ↦ maxDescendantBMatrixNormAtScale Q (Q.scale - l) F := by
  simp only [geometricNorm, LambdaSq_infinity, LambdaSqInfinity, Real.rpow_eq_pow, neg_mul]

omit [NeZero d] in
private theorem lambdaSq_infinity_inv_eq (Q : TriadicCube d) (F : TriadicCoeffFamily d) (s : ℝ) :
    (lambdaSq Q s .infinity F)⁻¹ = geometricNorm (2 * s) .infinity
      fun l : ℕ ↦ maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - l) F := by
  simp only [geometricNorm, lambdaSq_infinity, lambdaSqInfinity, Real.rpow_eq_pow, neg_mul,
    inv_inv]

/-- The exponent `q/2`, with `∞/2 = ∞`. -/
@[expose] noncomputable def halfExponent : MultiscaleExponent → MultiscaleExponent
  | .finite q => .finite (q / 2)
  | .infinity => .infinity

private theorem halfExponent_isAdmissible {q : MultiscaleExponent}
    (hq : ∀ r, q = .finite r → 2 ≤ r) : (halfExponent q).IsAdmissible := by
  cases q with
  | finite q => exact (one_le_div two_pos).2 (hq q rfl)
  | infinity => trivial

omit [NeZero d] in
/-- `Λ_{s,q}` is the geometric norm of order `2s` and exponent `q/2` of the maxima of `|b|`. -/
theorem LambdaSq_eq_geometricNorm (Q : TriadicCube d) (F : TriadicCoeffFamily d) (s : ℝ)
    (q : MultiscaleExponent) :
    LambdaSq Q s q F = geometricNorm (2 * s) (halfExponent q)
      fun l : ℕ ↦ maxDescendantBMatrixNormAtScale Q (Q.scale - l) F := by
  cases q with
  | finite q => exact LambdaSq_finite_eq Q F s q
  | infinity => exact LambdaSq_infinity_eq Q F s

/-- `λ_{s,q}^{-1}` is the geometric norm of order `2s` and exponent `q/2` of the maxima of
`|σ_*⁻¹|`. -/
theorem lambdaSq_inv_eq_geometricNorm (Q : TriadicCube d) (F : TriadicCoeffFamily d) {s : ℝ}
    (hs : 0 < s) {q : MultiscaleExponent} (hq : q.IsAdmissible) :
    (lambdaSq Q s q F)⁻¹ = geometricNorm (2 * s) (halfExponent q)
      fun l : ℕ ↦ maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - l) F := by
  cases q with
  | finite q =>
    refine lambdaSq_finite_inv_eq Q F (tsum_nonneg fun l ↦ mul_nonneg ?_ (Real.rpow_nonneg
      (maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q (sub_le_scale Q l) F) _))
    exact Homogenization.geometricWeight_nonneg l (mul_pos hs (one_pos.trans_le hq)).le
  | infinity => exact lambdaSq_infinity_inv_eq Q F s

/-- `σ⁻¹ |b|` at one scale, by the response at that scale. -/
private theorem maxB_le (Q : TriadicCube d) {k : ℤ} (hk : k ≤ Q.scale) (F : TriadicCoeffFamily d)
    {σ : ℝ} (hσ : 0 < σ) :
    σ⁻¹ * maxDescendantBMatrixNormAtScale Q k F ≤
      1 + 2 * scaleResponseAtScale Q k .infinity F (scalarMatrix σ) ^ 2 +
        √2 * scaleResponseAtScale Q k .infinity F (scalarMatrix σ) := by
  have h0 := maxDescendantNormalizedBlockResponseAtScale_nonneg Q hk F (scalarMatrix σ)
  rw [scaleResponseAtScale_infinity_sq_eq Q hk, scaleResponseAtScale_infinity_eq,
    Real.rpow_eq_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul two_pos.le, inv_mul_le_iff₀ hσ]
  refine finsetSupReal_le _ (descendantsAtScale_nonempty Q hk) fun R hR ↦ ?_
  rw [← inv_mul_le_iff₀ hσ]
  have h := le_finsetSupReal _ (fun R ↦ normalizedBlockResponseMax R F (scalarMatrix σ)) hR
  refine (inv_mul_coarseBMatrixNorm_le_one_add_add_sqrt R F hσ).trans ?_
  gcongr <;> exact h

/-- `σ |σ_*⁻¹|` at one scale, by the response at that scale. -/
private theorem maxSigmaStarInv_le (Q : TriadicCube d) {k : ℤ} (hk : k ≤ Q.scale)
    (F : TriadicCoeffFamily d) {σ : ℝ} (hσ : 0 < σ) :
    σ * maxDescendantSigmaStarInvMatrixNormAtScale Q k F ≤
      1 + 2 * scaleResponseAtScale Q k .infinity F (scalarMatrix σ) ^ 2 +
        √2 * scaleResponseAtScale Q k .infinity F (scalarMatrix σ) := by
  have h0 := maxDescendantNormalizedBlockResponseAtScale_nonneg Q hk F (scalarMatrix σ)
  rw [scaleResponseAtScale_infinity_sq_eq Q hk, scaleResponseAtScale_infinity_eq,
    Real.rpow_eq_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul two_pos.le, ← le_div_iff₀' hσ]
  refine finsetSupReal_le _ (descendantsAtScale_nonempty Q hk) fun R hR ↦ ?_
  rw [le_div_iff₀' hσ]
  have h := le_finsetSupReal _ (fun R ↦ normalizedBlockResponseMax R F (scalarMatrix σ)) hR
  refine (mul_coarseSigmaStarInvMatrixNorm_le_one_add_add_sqrt R F hσ).trans ?_
  gcongr <;> exact h

/-- The matrix norms at all scales are bounded. -/
theorem exists_maxNorms_le (Q : TriadicCube d) (F : TriadicCoeffFamily d) :
    ∃ C : ℝ, ∀ l : ℕ, maxDescendantBMatrixNormAtScale Q (Q.scale - l) F ≤ C ∧
      maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - l) F ≤ C := by
  obtain ⟨U, hU⟩ : ∃ U, U = Real.rpow (normalizedBlockResponseUniformBound Q F
    (scalarMatrix (1 : ℝ))) (1 / 2 : ℝ) := ⟨_, rfl⟩
  have h : ∀ l : ℕ, 1 + 2 * scaleResponseAtScale Q (Q.scale - l) .infinity F
      (scalarMatrix (1 : ℝ)) ^ 2 + √2 * scaleResponseAtScale Q (Q.scale - l) .infinity F
        (scalarMatrix (1 : ℝ)) ≤ 1 + 2 * U ^ 2 + √2 * U := fun l ↦ by
    have h0 := scaleResponse_depth_nonneg Q F (scalarMatrix (1 : ℝ)) l
    have h1 := scaleResponse_depth_le_uniform Q F (scalarMatrix (1 : ℝ)) l
    rw [← hU] at h1
    gcongr
  refine ⟨1 + 2 * U ^ 2 + √2 * U, fun l ↦ ⟨?_, ?_⟩⟩
  · simpa using (maxB_le Q (sub_le_scale Q l) F one_pos).trans (h l)
  · simpa using (maxSigmaStarInv_le Q (sub_le_scale Q l) F one_pos).trans (h l)

/-- **ABK26 (2.58), first part**: `Λ_{s,q}(□_m) ≤ Λ_{sq/p,p}(□_m)` for `1 ≤ q ≤ p < ∞`. -/
theorem LambdaSq_finite_le_of_le (Q : TriadicCube d) (F : TriadicCoeffFamily d) {s p q : ℝ}
    (hs : 0 < s) (hq : 1 ≤ q) (hqp : q ≤ p) :
    LambdaSq Q s (.finite q) F ≤ LambdaSq Q (s * q / p) (.finite p) F := by
  have hq0 : 0 < q := one_pos.trans_le hq
  obtain ⟨C, hC⟩ := exists_maxNorms_le Q F
  rw [LambdaSq_finite_eq, LambdaSq_finite_eq]
  refine (geometricNorm_finite_le_of_le (p := p / 2) (by positivity : 0 < 2 * s)
    (half_pos hq0) (by linarith)
    (fun l ↦ maxDescendantBMatrixNormAtScale_nonneg Q (sub_le_scale Q l) F)
    fun l ↦ (hC l).1).trans_eq ?_
  congr 1
  have : p ≠ 0 := (hq0.trans_le hqp).ne'
  field_simp

/-- **ABK26 (2.58), second part**: `λ_{s,q}^{-1}(□_m) ≤ λ_{sq/p,p}^{-1}(□_m)` for
`1 ≤ q ≤ p < ∞`. -/
theorem lambdaSq_finite_inv_le_of_le (Q : TriadicCube d) (F : TriadicCoeffFamily d) {s p q : ℝ}
    (hs : 0 < s) (hq : 1 ≤ q) (hqp : q ≤ p) :
    (lambdaSq Q s (.finite q) F)⁻¹ ≤ (lambdaSq Q (s * q / p) (.finite p) F)⁻¹ := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hp0 : 0 < p := hq0.trans_le hqp
  obtain ⟨C, hC⟩ := exists_maxNorms_le Q F
  rw [lambdaSq_inv_eq_geometricNorm Q F hs (q := .finite q) hq,
    lambdaSq_inv_eq_geometricNorm Q F (by positivity) (q := .finite p) (hq.trans hqp)]
  refine (geometricNorm_finite_le_of_le (p := p / 2) (by positivity : 0 < 2 * s)
    (half_pos hq0) (by linarith)
    (fun l ↦ maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q (sub_le_scale Q l) F)
    fun l ↦ (hC l).2).trans_eq ?_
  rw [halfExponent]
  congr 1
  field_simp

private theorem error_sq_eq (Q : TriadicCube d) (F : TriadicCoeffFamily d) (a0 : Mat d) {s : ℝ}
    (hs : 0 < s) {q : MultiscaleExponent} (hq : q.IsAdmissible) :
    HomogenizationErrorOnCube Q s .infinity q F a0 ^ 2 = geometricNorm (2 * s) (halfExponent q)
      fun l : ℕ ↦ scaleResponseAtScale Q (Q.scale - l) .infinity F a0 ^ 2 := by
  cases q with
  | finite q =>
    exact geometricNorm_finite_sq hs (one_pos.trans_le hq) (scaleResponse_depth_nonneg Q F a0)
  | infinity =>
    exact geometricNorm_infinity_sq hs (scaleResponse_depth_nonneg Q F a0)
      (scaleResponse_depth_le_uniform Q F a0)

private theorem geometricNorm_half_le (Q : TriadicCube d) (F : TriadicCoeffFamily d) (a0 : Mat d)
    {s : ℝ} (hs : 0 < s) {q : MultiscaleExponent} (hq : q.IsAdmissible) :
    geometricNorm (2 * s) (halfExponent q)
        (fun l : ℕ ↦ scaleResponseAtScale Q (Q.scale - l) .infinity F a0) ≤
      HomogenizationErrorOnCube Q s .infinity q F a0 := by
  have h2 : 0 < 2 * s := by positivity
  cases q with
  | finite q =>
    have hq0 : 0 < q := one_pos.trans_le hq
    refine (geometricNorm_finite_le_of_le h2 (half_pos hq0) (half_le_self hq0.le)
      (scaleResponse_depth_nonneg Q F a0) (scaleResponse_depth_le_uniform Q F a0)).trans_eq ?_
    rw [show 2 * s * (q / 2) / q = s by field_simp]
    rfl
  | infinity =>
    exact geometricNorm_antitone_of_monotone (q := .infinity) hs (by linarith) trivial
      (scaleResponse_depth_nonneg Q F a0) (scaleResponse_depth_le_uniform Q F a0)
      (scaleResponse_depth_monotone Q F a0)

/-- **ABK26 (2.63), first inequality**, for `q ∈ [2, ∞]`:
`½ ℰ_{s,∞,q}(□_m; a, σ)² ≤ max {σ⁻¹ Λ_{s,q}(□_m), σ λ_{s,q}^{-1}(□_m)}`. -/
theorem half_homogenizationErrorOnCube_sq_le_max (Q : TriadicCube d) (F : TriadicCoeffFamily d)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) {q : MultiscaleExponent} (hqa : q.IsAdmissible)
    (hq : ∀ r, q = .finite r → 2 ≤ r) :
    1 / 2 * HomogenizationErrorOnCube Q s .infinity q F (scalarMatrix σ) ^ 2 ≤
      max (σ⁻¹ * LambdaSq Q s q F) (σ * (lambdaSq Q s q F)⁻¹) := by
  obtain ⟨C, hC⟩ := exists_maxNorms_le Q F
  have h2 : 0 < 2 * s := by positivity
  have hq' := halfExponent_isAdmissible hq
  have hB0 : ∀ l : ℕ, 0 ≤ maxDescendantBMatrixNormAtScale Q (Q.scale - l) F := fun l ↦
    maxDescendantBMatrixNormAtScale_nonneg Q (sub_le_scale Q l) F
  have hS0 : ∀ l : ℕ, 0 ≤ maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - l) F :=
    fun l ↦ maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q (sub_le_scale Q l) F
  have hσ' := inv_pos.2 hσ
  have hB : ∀ l : ℕ, σ⁻¹ * maxDescendantBMatrixNormAtScale Q (Q.scale - l) F ≤ σ⁻¹ * C :=
    fun l ↦ mul_le_mul_of_nonneg_left (hC l).1 hσ'.le
  have hS : ∀ l : ℕ, σ * maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - l) F ≤ σ * C :=
    fun l ↦ mul_le_mul_of_nonneg_left (hC l).2 hσ.le
  have key : HomogenizationErrorOnCube Q s .infinity q F (scalarMatrix σ) ^ 2 ≤
      σ⁻¹ * LambdaSq Q s q F + σ * (lambdaSq Q s q F)⁻¹ := by
    rw [error_sq_eq Q F _ hs hqa, LambdaSq_eq_geometricNorm,
      lambdaSq_inv_eq_geometricNorm Q F hs hqa,
      ← geometricNorm_const_mul h2 hq' hB0 hσ'.le, ← geometricNorm_const_mul h2 hq' hS0 hσ.le]
    refine (geometricNorm_mono h2 hq' (fun l ↦ sq_nonneg _) (fun l ↦ ?_)
      fun l ↦ add_le_add (hB l) (hS l)).trans (geometricNorm_add_le h2 hq'
        (fun l ↦ mul_nonneg hσ'.le (hB0 l)) hB (fun l ↦ mul_nonneg hσ.le (hS0 l)) hS)
    rw [scaleResponseAtScale_infinity_sq_eq Q (sub_le_scale Q l)]
    linarith [maxDescendantNormalizedBlockResponseAtScale_scalarMatrix_le_sub_two Q
      (sub_le_scale Q l) F hσ]
  linarith [le_max_left (σ⁻¹ * LambdaSq Q s q F) (σ * (lambdaSq Q s q F)⁻¹),
    le_max_right (σ⁻¹ * LambdaSq Q s q F) (σ * (lambdaSq Q s q F)⁻¹)]

/-- **ABK26 (2.63), second inequality**, for `q ∈ [2, ∞]`:
`max {σ⁻¹ Λ_{s,q}(□_m), σ λ_{s,q}^{-1}(□_m)} ≤ 1 + 2 ℰ² + √2 ℰ` with `ℰ = ℰ_{s,∞,q}(□_m; a, σ)`. -/
theorem max_ellipticity_le_homogenizationErrorOnCube (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) {q : MultiscaleExponent}
    (hqa : q.IsAdmissible) (hq : ∀ r, q = .finite r → 2 ≤ r) :
    max (σ⁻¹ * LambdaSq Q s q F) (σ * (lambdaSq Q s q F)⁻¹) ≤
      1 + 2 * HomogenizationErrorOnCube Q s .infinity q F (scalarMatrix σ) ^ 2 +
        √2 * HomogenizationErrorOnCube Q s .infinity q F (scalarMatrix σ) := by
  have h2 : 0 < 2 * s := by positivity
  have hq' := halfExponent_isAdmissible hq
  obtain ⟨U, hU⟩ : ∃ U, U = Real.rpow (normalizedBlockResponseUniformBound Q F
    (scalarMatrix σ)) (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun l : ℕ ↦
    scaleResponseAtScale Q (Q.scale - l) .infinity F (scalarMatrix σ) := ⟨_, rfl⟩
  have h0 : ∀ l, 0 ≤ S l := fun l ↦ by
    rw [hS]
    exact scaleResponse_depth_nonneg Q F _ l
  have h1 : ∀ l, S l ≤ U := fun l ↦ by
    rw [hS, hU]
    exact scaleResponse_depth_le_uniform Q F _ l
  -- the common bound for a sequence with the one-scale estimate
  have key : ∀ H : ℕ → ℝ, (∀ l, 0 ≤ H l) → (∀ l, H l ≤ 1 + 2 * S l ^ 2 + √2 * S l) →
      geometricNorm (2 * s) (halfExponent q) H ≤
        1 + 2 * HomogenizationErrorOnCube Q s .infinity q F (scalarMatrix σ) ^ 2 +
          √2 * HomogenizationErrorOnCube Q s .infinity q F (scalarMatrix σ) := by
    intro H hH0 hH
    have e1 : ∀ l, 2 * S l ^ 2 ≤ 2 * U ^ 2 := fun l ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 l) (h1 l) 2) two_pos.le
    have e2 : ∀ l, √2 * S l ≤ √2 * U := fun l ↦
      mul_le_mul_of_nonneg_left (h1 l) (Real.sqrt_nonneg 2)
    have p1 : ∀ l, 0 ≤ 2 * S l ^ 2 := fun l ↦ by positivity
    have p2 : ∀ l, 0 ≤ √2 * S l := fun l ↦ mul_nonneg (Real.sqrt_nonneg 2) (h0 l)
    refine (geometricNorm_mono h2 hq' hH0 hH fun l ↦
      add_le_add (add_le_add_right (e1 l) 1) (e2 l)).trans ?_
    refine (geometricNorm_add_le h2 hq' (fun l ↦ add_nonneg one_pos.le (p1 l))
      (fun l ↦ add_le_add_right (e1 l) 1) p2 e2).trans (add_le_add ?_ ?_)
    · refine (geometricNorm_add_le (H := fun _ ↦ 1) h2 hq' (fun _ ↦ one_pos.le)
        (fun _ ↦ le_rfl) p1 e1).trans_eq ?_
      rw [geometricNorm_const h2 hq' one_pos.le,
        geometricNorm_const_mul h2 hq' (fun l ↦ sq_nonneg (S l)) two_pos.le,
        error_sq_eq Q F _ hs hqa, hS]
    · rw [geometricNorm_const_mul h2 hq' h0 (Real.sqrt_nonneg 2), hS]
      exact mul_le_mul_of_nonneg_left (geometricNorm_half_le Q F _ hs hqa) (Real.sqrt_nonneg 2)
  have hσ' := inv_pos.2 hσ
  refine max_le ?_ ?_
  · rw [LambdaSq_eq_geometricNorm, ← geometricNorm_const_mul h2 hq'
      (fun l ↦ maxDescendantBMatrixNormAtScale_nonneg Q (sub_le_scale Q l) F) hσ'.le]
    refine key _ (fun l ↦ mul_nonneg hσ'.le
      (maxDescendantBMatrixNormAtScale_nonneg Q (sub_le_scale Q l) F)) fun l ↦ ?_
    rw [hS]
    exact maxB_le Q (sub_le_scale Q l) F hσ
  · rw [lambdaSq_inv_eq_geometricNorm Q F hs hqa, ← geometricNorm_const_mul h2 hq'
      (fun l ↦ maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q (sub_le_scale Q l) F) hσ.le]
    refine key _ (fun l ↦ mul_nonneg hσ.le
      (maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q (sub_le_scale Q l) F)) fun l ↦ ?_
    rw [hS]
    exact maxSigmaStarInv_le Q (sub_le_scale Q l) F hσ

end AnomalousScaling
