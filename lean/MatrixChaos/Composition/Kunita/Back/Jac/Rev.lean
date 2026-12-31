module

public import MatrixChaos.Composition.Kunita.Back.Grid
public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Frozen.Defs.fieldStochSumMul
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.NvJacobian.Entry

/-! # The `θ = 1` Jacobian sums as sums of derivatives of the reversed noise

The entry `(i, j)` of `fieldStochSumMul 1 c Z (D W)ᵀ X s t N` is the sum over the reversed grid of
`c_k D(V_{v_{k+1}} - V_{v_k})(X_{t - v_k}) (row i of Z_{t - v_k})` in the coordinate `j`, with `V` the
reversed noise (`sections/01-statements.tex:243-245`).
-/

public section

open Finset Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {s t : ℝ≥0} {N : ℕ}

/-- The entry `(i, j)` of `(D f(y))ᵀ` applied to a row `r`: `(D f(y) r)_j`. -/
theorem row_mul_jacobian_transpose (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (G : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (G * (jacobian (fun z => (f z : Fin d → ℝ)) y)ᵀ) i j =
      fderiv ℝ f y (WithLp.toLp 2 (G i)) j := by
  have : (WithLp.toLp 2 (G i) : EuclideanSpace ℝ (Fin d)) =
      ∑ a, G i a • EuclideanSpace.single a (1 : ℝ) := by
    ext b
    simp [Pi.single_apply]
  rw [this, map_sum]
  simp only [mul_apply, nvJac_apply_fderiv, map_smul]
  simp [WithLp.ofLp_sum]

/-- **The `θ = 1` Jacobian sum along the reversed grid.** -/
theorem fieldStochSumMul_one_apply_rev (hst : s ≤ t) (hN : 0 < N) (c : ℝ≥0 → ℝ)
    (Zf : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hW : ∀ u ω, Differentiable ℝ (W u ω)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω)
    (i j : Fin d) :
    fieldStochSumMul 1 c Zf (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ) X s t N
        ω i j =
      ∑ k ∈ range N, c (t - kunitaGrid 0 (t - s) N (k + 1)) *
        fderiv ℝ (fun z => revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω z -
          revNoise W t (kunitaGrid 0 (t - s) N k) ω z) (X (t - kunitaGrid 0 (t - s) N k) ω)
          (WithLp.toLp 2 (Zf (t - kunitaGrid 0 (t - s) N k) ω i)) j := by
  have hs : ∀ j, j < N → t - kunitaGrid 0 (t - s) N j = kunitaGrid s t N (N - j) :=
    fun j hj => kunitaBack_sub_grid hst hN hj.le
  have hs' : ∀ j, j < N → t - kunitaGrid 0 (t - s) N (j + 1) = kunitaGrid s t N (N - 1 - j) :=
    fun j hj => by
      rw [kunitaBack_sub_grid hst hN hj, show N - (j + 1) = N - 1 - j by omega]
  unfold fieldStochSumMul
  rw [Matrix.sum_apply, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < N := mem_range.1 hk
  have e1 : ∀ (a b : ℝ≥0) (k : ℕ), a + ((k : ℝ≥0) + 1) * (b - a) / N = kunitaGrid a b N (k + 1) :=
    fun a b k => by simp [kunitaGrid]
  have e0 : ∀ (a b : ℝ≥0) (k : ℕ), a + (k : ℝ≥0) * (b - a) / N = kunitaGrid a b N k := fun _ _ _ => rfl
  simp only [e0, e1, sub_self, zero_smul, one_smul, zero_add, Matrix.smul_apply, smul_eq_mul]
  rw [show N - 1 - k + 1 = N - k by omega, ← hs k hk', ← hs' k hk']
  have hf : (fun z => revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω z -
      revNoise W t (kunitaGrid 0 (t - s) N k) ω z) = fun z =>
      W (t - kunitaGrid 0 (t - s) N k) ω z - W (t - kunitaGrid 0 (t - s) N (k + 1)) ω z := by
    funext z
    simp only [revNoise]
    abel
  rw [mul_sub, Matrix.sub_apply, row_mul_jacobian_transpose, row_mul_jacobian_transpose, hf,
    fderiv_fun_sub (hW _ _ _) (hW _ _ _), _root_.sub_apply]
  rfl

end MatrixChaos
