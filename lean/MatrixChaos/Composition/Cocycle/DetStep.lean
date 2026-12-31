module

public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Composition.Cocycle.Chain
import MatrixChaos.Composition.Moments.Steps
import MatrixChaos.Common.Euler.MomentsQ.DetExpansion
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # The determinant of the Euler Jacobian

Along a sequence of times `τ`, the Jacobian of the Euler composition is the ordered product of
`1 + b_k DΔ_kV (X_k)` (`sections/07-pf-composition.tex:3`), so its determinant is the product of the
step determinants.
-/

public section

open Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}

/-- The matrix `(g e_j)_i` of a continuous linear map of `ℝ^d`. -/
@[expose] noncomputable def clmMatrix (g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => g (EuclideanSpace.single j 1) i

/-- The `k`-th step matrix `b_k DΔ_kV (X_k)` of the Euler Jacobian along `τ`, started at `x`. -/
@[expose] noncomputable def flowStepJac
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (b : ℝ≥0 → ℝ≥0 → ℝ)
    (τ : ℕ → ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  b (τ k) (τ (k + 1)) • jacobian (fun z => ((V (τ (k + 1)) ω z - V (τ k) ω z :
    EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)) (flowEuler V b ((List.range (k + 1)).map τ) ω x)

/-- The quadratic variation increment `tr(B_k²)` of the Euler Jacobian steps. -/
@[expose] noncomputable def flowStepQuad
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (b : ℝ≥0 → ℝ≥0 → ℝ)
    (τ : ℕ → ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) : ℝ :=
  trace (flowStepJac V b τ x k ω * flowStepJac V b τ x k ω)

theorem jacobian_eq_clmMatrix (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    jacobian (fun z => (f z : Fin d → ℝ)) y = clmMatrix (fderiv ℝ f y) := by
  rw [jacobian_eq_toMatrix_fderiv]
  ext i j
  simp [clmMatrix, LinearMap.toMatrix_apply]

theorem continuous_clmMatrix : Continuous (clmMatrix (d := d)) :=
  continuous_pi fun i => continuous_pi fun j =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single j 1)).continuous

theorem abs_clmMatrix_le (g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : |clmMatrix g i j| ≤ ‖g‖ := by
  have h1 : |clmMatrix g i j| ≤ ‖g (EuclideanSpace.single j 1)‖ := by
    simpa only [clmMatrix, of_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (g (EuclideanSpace.single j 1)) i
  refine h1.trans ((g.le_opNorm _).trans ?_)
  simp

theorem frobNorm_clmMatrix_le (g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    frobNorm (clmMatrix g) ≤ d * ‖g‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [frobNorm_sq_eq_sum_entries, mul_pow]
  calc ∑ i, ∑ j, clmMatrix g i j ^ 2 ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖g‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          sq_le_sq' (neg_le_of_abs_le (abs_clmMatrix_le g i j)) (le_of_abs_le (abs_clmMatrix_le g i j))
    _ = _ := by simp [sq]; ring

/-- `|tr(M²)| ≤ ‖M‖_F²`. -/
theorem abs_trace_mul_self_le (M : Matrix (Fin d) (Fin d) ℝ) :
    |trace (M * M)| ≤ frobNorm M ^ 2 := by
  rw [frobNorm_sq_eq_sum_entries]
  simp only [trace, diag, mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i, |∑ j, M i j * M j i| ≤ ∑ j, (M i j ^ 2 + M j i ^ 2) / 2 := fun i =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; nlinarith [sq_abs (M i j), sq_abs (M j i), sq_nonneg (|M i j| - |M j i|)])
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => M j i ^ 2)]
  ring

/-- The determinant of the Jacobian of the Euler composition along `τ 0, …, τ N`. -/
theorem det_jacobian_flowEuler_range (hV : ∀ u ω, Differentiable ℝ (V u ω)) (τ : ℕ → ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    (jacobian (fun z => (flowEuler V b ((List.range (N + 1)).map τ) ω z : Fin d → ℝ)) x).det =
      ∏ k ∈ Finset.range N, (1 + flowStepJac V b τ x k ω).det := by
  induction N with
  | zero => simp [jacobian_id_eq_one]
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih, mul_comm, ← det_mul]
    congr 1
    rw [jacobian_eq_toMatrix_fderiv, fderiv_flowEuler_map_range_succ hV,
      jacobian_eq_toMatrix_fderiv (flowEuler V b _ ω),
      flowStepJac, jacobian_eq_toMatrix_fderiv (fun z => V (τ (N + 1)) ω z - V (τ N) ω z)]
    rw [ContinuousLinearMap.toLinearMap_mul, LinearMap.toMatrix_mul]
    congr 1
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_one, map_add, map_smul, LinearMap.toMatrix_one]

/-- Traceless steps with vanishing cubic and quadratic variations have determinant product tending
to one. -/
theorem tendsto_prod_det_one_add {m : ℕ → ℕ} (B : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (htr : ∀ j k, k < m j → trace (B j k) = 0)
    (hR : Filter.Tendsto (fun j => ∑ k ∈ Finset.range (m j), frobNorm (B j k) ^ 3) Filter.atTop
      (nhds 0))
    (hQ : Filter.Tendsto (fun j => ∑ k ∈ Finset.range (m j), trace (B j k * B j k)) Filter.atTop
      (nhds 0)) :
    Filter.Tendsto (fun j => ∏ k ∈ Finset.range (m j), det (1 + B j k)) Filter.atTop (nhds 1) := by
  obtain ⟨ε, K, hε, hK, H⟩ := log_det_one_add_cubic d
  have hsm : ∀ᶠ j in Filter.atTop, ∀ k ∈ Finset.range (m j), frobNorm (B j k) < ε := by
    filter_upwards [hR.eventually (gt_mem_nhds (pow_pos hε 3))] with j hj k hk
    have hh : frobNorm (B j k) ^ 3 ≤ ∑ k ∈ Finset.range (m j), frobNorm (B j k) ^ 3 :=
      Finset.single_le_sum (f := fun k => frobNorm (B j k) ^ 3)
        (fun _ _ => pow_nonneg (frobNorm_nonneg _) 3) hk
    exact lt_of_not_ge fun hge => (not_lt_of_ge ((pow_le_pow_left₀ hε.le hge 3).trans hh)) hj
  let G j := ∑ k ∈ Finset.range (m j), Real.log (det (1 + B j k))
  have hG : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun j => G j + (∑ k ∈ Finset.range (m j), trace (B j k * B j k)) / 2)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hR.const_mul K)
      filter_upwards [hsm] with j hj
      rw [Finset.sum_div, ← Finset.sum_add_distrib, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      simpa only [htr j k (Finset.mem_range.1 hk), sub_zero, abs_sub_comm, add_comm] using
        (H _ (hj k hk)).2
    have h2 := h1.sub (hQ.div_const 2)
    simpa only [zero_div, sub_zero, add_sub_cancel_right] using h2
  have hexp := (Real.continuous_exp.tendsto 0).comp hG
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [hsm] with j hj
  simp only [Function.comp_apply, G]
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun k hk => Real.exp_log (H _ (hj k hk)).1

end MatrixChaos
