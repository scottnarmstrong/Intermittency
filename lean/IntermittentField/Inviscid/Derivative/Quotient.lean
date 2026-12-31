module

public import IntermittentField.Inviscid.Derivative.Resolvent
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.Model.Solution.Poincare

/-! # Difference quotients of `t ↦ u^t - ℓ_e` (07:71)

With `∇u^t = e + ∇w_t` (`ivderiv_grad`) the resolvent identity `L_t^{-1} - L_s^{-1} = (t - s) L_t^{-1} Δ L_s^{-1}`
reads `w_s - w_t = (s - t) L_t^{-1}(∇u^s)`: Lipschitz bounds, continuity of `t ↦ w_t`, and the
slope formula. -/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form Filter
open scoped Topology
open Algsuperdiff.Frozen.Assumptions

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `∇u^t = e + ∇(u^t - ℓ_e)` as an element of `L²(D; ℝ^d)`. -/
@[expose] noncomputable def ivderiv_grad (e : Vec d) (ω : ℤ → ShellField d) (t : ℝ) :
    HilbertVectorL2 (cube (0 : Vec d) 0) :=
  ivderiv_X e + ZeroTraceSobolev.gradient (ivderiv_w e ω t)

/-- The resolvent identity of 07:71: `w_s - w_t = (s - t) L_t^{-1}(∇u^s)`. -/
theorem ivderiv_w_sub (e : Vec d) (ω : ℤ → ShellField d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ivderiv_w e ω s = (s - t) • ivderiv_R ω ht (ivderiv_grad e ω s) + ivderiv_w e ω t := by
  have h := Model.solutionZeroTrace_smul_add (cube_isDomain (0 : Vec d) 0)
    (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain (0 : Vec d) 0).2.1) (s - t) 0 e
    (hilbertVectorL2ToVectorL2 (ivderiv_grad e ω s)) 0
  have h2 := ivderiv_S_shift ω hs ht e 0
  rw [ivderiv_w_eq_S e ω hs, ivderiv_w_eq_S e ω ht]
  simp only [zero_add] at h2
  simp only [ivderiv_grad, ivderiv_w_eq_S e ω hs] at h ⊢
  simp only [smul_zero, zero_add, add_zero] at h
  exact h2.trans h

/-- Poincaré: `‖L_t^{-1} f‖ ≤ K ‖f‖` on `H¹₀(D)` for some constant `K`. -/
theorem ivderiv_R_bound (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f, ‖ivderiv_R ω ht f‖ ≤ K * ‖f‖ := by
  obtain ⟨C, hC, hp⟩ := Model.exists_poincare_zeroTraceSobolev (cube_isDomain (0 : Vec d) 0).1
    (cube_isDomain (0 : Vec d) 0).2.1
  refine ⟨(C + 1) / t, by positivity, fun f ↦ ?_⟩
  have h1 := ivderiv_R_energy ω ht f
  have h2 : ‖ivderiv_R ω ht f‖ ≤ ‖ZeroTraceSobolev.toL2 (ivderiv_R ω ht f)‖ +
      ‖ZeroTraceSobolev.gradient (ivderiv_R ω ht f)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ZeroTraceSobolev.norm_sq_eq]
    nlinarith [norm_nonneg (ZeroTraceSobolev.toL2 (ivderiv_R ω ht f)),
      norm_nonneg (ZeroTraceSobolev.gradient (ivderiv_R ω ht f))]
  calc _ ≤ _ := h2
    _ ≤ C * ‖ZeroTraceSobolev.gradient (ivderiv_R ω ht f)‖ +
      ‖ZeroTraceSobolev.gradient (ivderiv_R ω ht f)‖ := add_le_add (hp _) le_rfl
    _ ≤ (C + 1) * (‖f‖ / t) := by rw [← add_one_mul]; gcongr
    _ = _ := by ring

/-- Lipschitz bound for the gradient: `‖∇u^s - ∇u^t‖ ≤ |s - t| ‖∇u^s‖ / t`. -/
theorem ivderiv_grad_sub_le (e : Vec d) (ω : ℤ → ShellField d) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) :
    ‖ivderiv_grad e ω s - ivderiv_grad e ω t‖ ≤ |s - t| * ‖ivderiv_grad e ω s‖ / t := by
  have h : ivderiv_grad e ω s - ivderiv_grad e ω t = (s - t) • ZeroTraceSobolev.gradient
      (ivderiv_R ω ht (ivderiv_grad e ω s)) := by
    have hg : ivderiv_grad e ω s - ivderiv_grad e ω t =
        ZeroTraceSobolev.gradient (ivderiv_w e ω s - ivderiv_w e ω t) := by
      simp only [ivderiv_grad, map_sub]
      abel
    rw [hg, ivderiv_w_sub e ω hs ht, add_sub_cancel_right, map_smul]
  rw [h, norm_smul, Real.norm_eq_abs, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (ivderiv_R_energy ω ht _) (abs_nonneg _) |>.trans_eq
    (by ring)

/-- Near `t` the gradient norm at most doubles. -/
theorem ivderiv_grad_le (e : Vec d) (ω : ℤ → ShellField d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : |s - t| ≤ t / 2) : ‖ivderiv_grad e ω s‖ ≤ 2 * ‖ivderiv_grad e ω t‖ := by
  have h1 := ivderiv_grad_sub_le e ω hs ht
  have h2 : |s - t| * ‖ivderiv_grad e ω s‖ / t ≤ ‖ivderiv_grad e ω s‖ / 2 := by
    rw [div_le_iff₀ ht]
    nlinarith [norm_nonneg (ivderiv_grad e ω s)]
  have h3 := norm_sub_norm_le (ivderiv_grad e ω s) (ivderiv_grad e ω t)
  linarith only [h1, h2, h3]

/-- Near `t > 0`: positivity and `|s - t| ≤ t / 2`. -/
theorem ivderiv_eventually_near {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝 t, 0 < s ∧ |s - t| ≤ t / 2 := by
  filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  exact ⟨by linarith [(abs_lt.1 hs).1], hs.le⟩

/-- `t ↦ ∇u^t` is continuous in `L²(D; ℝ^d)` on `(0, ∞)`. -/
theorem ivderiv_continuousAt_grad (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (ivderiv_grad e ω) t := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun s : ℝ ↦ |s - t| * (2 * ‖ivderiv_grad e ω t‖ / t)) (𝓝 t) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := t))).abs.mul_const
      (2 * ‖ivderiv_grad e ω t‖ / t)).tendsto t
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
  filter_upwards [ivderiv_eventually_near ht] with s ⟨hs, hst⟩
  refine (ivderiv_grad_sub_le e ω hs ht).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by gcongr; exact ivderiv_grad_le e ω hs ht hst)
    (abs_nonneg _)

/-- `t ↦ u^t - ℓ_e ∈ H¹₀(D)` is continuous on `(0, ∞)`. -/
theorem ivderiv_continuousAt_w (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (ivderiv_w e ω) t := by
  obtain ⟨K, hK0, hK⟩ := ivderiv_R_bound ω ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun s : ℝ ↦ |s - t| * (K * (2 * ‖ivderiv_grad e ω t‖))) (𝓝 t) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := t))).abs.mul_const
      (K * (2 * ‖ivderiv_grad e ω t‖))).tendsto t
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
  filter_upwards [ivderiv_eventually_near ht] with s ⟨hs, hst⟩
  rw [ivderiv_w_sub e ω hs ht, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
  gcongr
  exact (hK _).trans (by gcongr; exact ivderiv_grad_le e ω hs ht hst)

end IntermittentField
