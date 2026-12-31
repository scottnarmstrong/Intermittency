module

public import MatrixChaos.Composition.Kunita.Back.Jac.Rev

/-! # The `θ = 1` minus `θ = 1/2` Jacobian sums along the reversed grid

Entry `(i, j)` of `fieldStochSumMul 1 - fieldStochSumMul (1/2)` along `(Z, X)` is the `j`th coordinate
of `∑_k (c_k/2) (D f_k(X_{k+1}) z̄_k - D f_k(X_k) z̄_k + D f_k(X_k) (z_{k+1} - z_k))`, where
`f_k = V_{v_{k+1}} - V_{v_k}` for the negated reversed noise `V = -revNoise W t`, `z_k` is the row
`i` of `Z_{t - v_k}`, `z̄_k = (z_k + z_{k+1})/2` and `c_k = c (t - v_{k+1})`
(`sections/01-statements.tex:243-245`).
-/

public section

open Finset Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {s t : ℝ≥0} {N : ℕ}

private theorem jacHalf_row_mul (W0 W1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h0 : Differentiable ℝ W0) (h1 : Differentiable ℝ W1) (y : EuclideanSpace ℝ (Fin d))
    (G : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (G * ((jacobian (fun z => (W1 z : Fin d → ℝ)) y)ᵀ - (jacobian (fun z => (W0 z : Fin d → ℝ)) y)ᵀ))
      i j = fderiv ℝ (fun z => W1 z - W0 z) y (WithLp.toLp 2 (G i)) j := by
  rw [Matrix.mul_sub, Matrix.sub_apply, row_mul_jacobian_transpose, row_mul_jacobian_transpose,
    fderiv_fun_sub (h1 y) (h0 y)]
  simp

private theorem jacHalf_term (W0 W1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h0 : Differentiable ℝ W0) (h1 : Differentiable ℝ W1) (X0 X1 : EuclideanSpace ℝ (Fin d))
    (Z0 Z1 : Matrix (Fin d) (Fin d) ℝ) (c θ : ℝ) (i j : Fin d) :
    (c • (((1 - θ) • Z0 + θ • Z1) *
      ((1 - θ) • ((jacobian (fun z => (W1 z : Fin d → ℝ)) X0)ᵀ -
          (jacobian (fun z => (W0 z : Fin d → ℝ)) X0)ᵀ) +
        θ • ((jacobian (fun z => (W1 z : Fin d → ℝ)) X1)ᵀ -
          (jacobian (fun z => (W0 z : Fin d → ℝ)) X1)ᵀ)))) i j =
    c * ((1 - θ) * fderiv ℝ (fun z => W1 z - W0 z) X0 ((1 - θ) • (WithLp.toLp 2 (Z0 i) :
        EuclideanSpace ℝ (Fin d)) + θ • (WithLp.toLp 2 (Z1 i) : EuclideanSpace ℝ (Fin d))) j +
      θ * fderiv ℝ (fun z => W1 z - W0 z) X1 ((1 - θ) • (WithLp.toLp 2 (Z0 i) :
        EuclideanSpace ℝ (Fin d)) + θ • (WithLp.toLp 2 (Z1 i) : EuclideanSpace ℝ (Fin d))) j) := by
  have hG : (WithLp.toLp 2 (((1 - θ) • Z0 + θ • Z1) i) : EuclideanSpace ℝ (Fin d)) =
      (1 - θ) • (WithLp.toLp 2 (Z0 i) : EuclideanSpace ℝ (Fin d)) +
        θ • (WithLp.toLp 2 (Z1 i) : EuclideanSpace ℝ (Fin d)) := by
    ext b; simp
  rw [Matrix.smul_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, jacHalf_row_mul W0 W1 h0 h1, jacHalf_row_mul W0 W1 h0 h1,
    hG, smul_eq_mul]
  simp only [smul_eq_mul]

/-- The derivative of the increment of the negated reversed noise. -/
theorem jacHalf_fderiv_negRev {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ≥0} (a b : ℝ≥0) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => -revNoise W t a ω z - -revNoise W t b ω z) y =
      -fderiv ℝ (fun z => W (t - b) ω z - W (t - a) ω z) y := by
  rw [← fderiv_neg]
  congr 1
  funext z
  simp only [revNoise, Pi.neg_apply]
  abel

/-- **The difference of the `θ = 1` and `θ = 1/2` Jacobian sums along the reversed grid.** -/
theorem fieldStochSumMul_one_sub_half_apply_rev (hst : s ≤ t) (hN : 0 < N) (c : ℝ≥0 → ℝ)
    (Zf : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hW : ∀ u ω, Differentiable ℝ (W u ω)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω)
    (i j : Fin d) :
    fieldStochSumMul 1 c Zf (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ) X s t N
        ω i j -
      fieldStochSumMul (1 / 2) c Zf (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
        X s t N ω i j =
      (∑ k ∈ range N, (c (t - kunitaGrid 0 (t - s) N (k + 1)) / 2) •
        (fderiv ℝ (fun z => -revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω z -
            -revNoise W t (kunitaGrid 0 (t - s) N k) ω z)
          (X (t - kunitaGrid 0 (t - s) N (k + 1)) ω)
          ((1 / 2 : ℝ) • (WithLp.toLp 2 (Zf (t - kunitaGrid 0 (t - s) N k) ω i) +
            WithLp.toLp 2 (Zf (t - kunitaGrid 0 (t - s) N (k + 1)) ω i))) -
        fderiv ℝ (fun z => -revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω z -
            -revNoise W t (kunitaGrid 0 (t - s) N k) ω z)
          (X (t - kunitaGrid 0 (t - s) N k) ω)
          ((1 / 2 : ℝ) • (WithLp.toLp 2 (Zf (t - kunitaGrid 0 (t - s) N k) ω i) +
            WithLp.toLp 2 (Zf (t - kunitaGrid 0 (t - s) N (k + 1)) ω i))) +
        fderiv ℝ (fun z => -revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω z -
            -revNoise W t (kunitaGrid 0 (t - s) N k) ω z)
          (X (t - kunitaGrid 0 (t - s) N k) ω)
          (WithLp.toLp 2 (Zf (t - kunitaGrid 0 (t - s) N (k + 1)) ω i) -
            WithLp.toLp 2 (Zf (t - kunitaGrid 0 (t - s) N k) ω i)))) j := by
  have hs : ∀ j, j < N → t - kunitaGrid 0 (t - s) N j = kunitaGrid s t N (N - j) :=
    fun j hj => kunitaBack_sub_grid hst hN hj.le
  have hs' : ∀ j, j < N → t - kunitaGrid 0 (t - s) N (j + 1) = kunitaGrid s t N (N - 1 - j) :=
    fun j hj => by
      rw [kunitaBack_sub_grid hst hN hj, show N - (j + 1) = N - 1 - j by omega]
  unfold fieldStochSumMul
  simp only [Matrix.sum_apply]
  rw [← sum_sub_distrib, ← sum_range_reflect]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < N := mem_range.1 hk
  have e1 : ∀ (a b : ℝ≥0) (k : ℕ), a + ((k : ℝ≥0) + 1) * (b - a) / N = kunitaGrid a b N (k + 1) :=
    fun a b k => by simp [kunitaGrid]
  have e0 : ∀ (a b : ℝ≥0) (k : ℕ), a + (k : ℝ≥0) * (b - a) / N = kunitaGrid a b N k := fun _ _ _ => rfl
  simp only [e0, e1]
  rw [show N - 1 - k + 1 = N - k by omega, ← hs k hk', ← hs' k hk']
  rw [jacHalf_term _ _ (hW _ _) (hW _ _), jacHalf_term _ _ (hW _ _) (hW _ _)]
  simp only [jacHalf_fderiv_negRev, _root_.neg_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply,
    PiLp.sub_apply, map_add, map_sub, map_smul, smul_eq_mul]
  ring

end MatrixChaos
