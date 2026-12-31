module

public import QuenchedIntermittency.Flat.Analytic.Setup.Divergence
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # The operators `T(h)` on `X = h^{0,1/2}(D̄)` (`07-flat.tex`, Step 2)

For a bounded linear `R : X^d → X` (the solution operator `𝓡_k g = u_g`) and `h ∈ 𝓑`,
`T_R(h) z = R (z ∇·h)`, with `(∇·h)_j = ∑_i ∂_i h_{ij}`. The map `h ↦ T_R(h)` is a continuous
linear map `𝓑 → 𝓛(X)` (`qiflatA_T`), with `‖T_R(h)‖ ≤ ‖R‖ (d + d²) ‖h‖`. If `R` maps the unit ball
of `X^d` into a bounded set of `C^{0,α}(D̄)`, `α > 1/2`, then `T_R(h)` is compact
(`qiflatA_isCompactOperator_T`). `X^d` carries the sup norm of `Fin d → X` (equivalent to the sum
of the norms of the paper). -/

public noncomputable section

open Filter Topology

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

/-- The bound `‖z ∇·h‖ ≤ (d + d²) ‖h‖ ‖z‖`, as a function of `j`. -/
theorem qiflatA_norm_mulFun_le (h : SkewC2 d) (z : qiLittleHolder d) :
    ‖fun j ↦ qiholder_littleMul z (qiflatA_div d h j)‖ ≤ (d + d * d) * ‖h‖ * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  refine (qiholder_norm_littleMul_le _ _).trans ?_
  have := (norm_le_pi_norm (qiflatA_div d h) j).trans (qiflatA_norm_div_le h)
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg z)).trans (mul_comm _ _).le

/-- `(h, z) ↦ z ∇·h`, the continuous bilinear map `𝓑 × X → X^d`. -/
@[expose] def qiflatA_mulDiv (d : ℕ) :
    SkewC2 d →L[ℝ] qiLittleHolder d →L[ℝ] (Fin d → qiLittleHolder d) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun h z j ↦ qiholder_littleMul z (qiflatA_div d h j))
      (fun h h' z ↦ funext fun j ↦ by simp)
      (fun c h z ↦ funext fun j ↦ by simp)
      (fun h z z' ↦ funext fun j ↦ by simp)
      (fun c h z ↦ funext fun j ↦ by simp))
    (d + d * d) qiflatA_norm_mulFun_le

@[simp] theorem qiflatA_mulDiv_apply (h : SkewC2 d) (z : qiLittleHolder d) (j : Fin d) :
    qiflatA_mulDiv d h z j = qiholder_littleMul z (qiflatA_div d h j) := rfl

theorem qiflatA_norm_mulDiv_le (h : SkewC2 d) (z : qiLittleHolder d) :
    ‖qiflatA_mulDiv d h z‖ ≤ (d + d * d) * ‖h‖ * ‖z‖ :=
  qiflatA_norm_mulFun_le h z

/-- The operators `T_R(h) z = R (z ∇·h)` (`T_k(h)` for `R = 𝓡_k`, `T_0(h)` for `R = 𝓡_0`), linear
and continuous in `h`. -/
@[expose] def qiflatA_T (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) :
    SkewC2 d →L[ℝ] qiLittleHolder d →L[ℝ] qiLittleHolder d :=
  (ContinuousLinearMap.compL ℝ (qiLittleHolder d) (Fin d → qiLittleHolder d)
    (qiLittleHolder d) R).comp (qiflatA_mulDiv d)

@[simp] theorem qiflatA_T_apply (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d)
    (h : SkewC2 d) (z : qiLittleHolder d) : qiflatA_T R h z = R (qiflatA_mulDiv d h z) := rfl

/-- `‖T_R(h)‖ ≤ ‖R‖ (d + d²) ‖h‖`. -/
theorem qiflatA_norm_T_le (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) (h : SkewC2 d) :
    ‖qiflatA_T R h‖ ≤ ‖R‖ * ((d + d * d) * ‖h‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [qiflatA_T_apply]
  refine (R.le_opNorm _).trans ?_
  have := qiflatA_norm_mulDiv_le h z
  nlinarith [norm_nonneg R, norm_nonneg h, norm_nonneg z]

/-- `T_k(h) z → T_0(h) z` as soon as `𝓡_k g → 𝓡_0 g` for every `g`. -/
theorem qiflatA_tendsto_T {ι : Type*} {l : Filter ι}
    {R : ι → (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d}
    {R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d}
    (hR : ∀ g, Tendsto (fun k ↦ R k g) l (𝓝 (R₀ g))) (h : SkewC2 d) (z : qiLittleHolder d) :
    Tendsto (fun k ↦ qiflatA_T (R k) h z) l (𝓝 (qiflatA_T R₀ h z)) :=
  hR _

/-- If `R` maps the unit ball of `X^d` into the `C^{0,α}`-ball of radius `C`, `α > 1/2`, then
`T_R(h)` is a compact operator of `X`. -/
theorem qiflatA_isCompactOperator_T (hα : 1 / 2 < α)
    (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ g x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ α) (h : SkewC2 d) :
    IsCompactOperator (qiflatA_T R h) := by
  refine qiholder_isCompactOperator (d := d) (qiflatA_T R h) hα
    (C := C * ((d + d * d) * ‖h‖)) fun z hz x y ↦ ?_
  rw [qiflatA_T_apply]
  refine (hR _ x y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
  have := qiflatA_norm_mulDiv_le h z
  exact mul_le_mul_of_nonneg_left (this.trans (mul_le_of_le_one_right (by positivity) hz)) hC

end QuenchedIntermittency.Flat
