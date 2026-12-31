module

public import IntermittentField.Inviscid.Derivative.Quotient
import AnomalousScaling.Frozen.eq_solution_iff

/-! # Step 1 of Theorem 3.1(a) (07:71–72): `t ↦ u^t - ℓ_e ∈ H¹₀(D)` is `C¹` on `(0, ∞)` with `L_t u̇^t = Δu^t`

`ivderiv_hasDerivAt` and `ivderiv_dot_eq` identify the derivative as `L_t^{-1}(∇u^t)`; `ivderiv_weak`
is the weak form of `L_t u̇^t = Δu^t`; `ivderiv_continuousAt_dot` and `ivderiv_contDiffOn` give `C¹`. -/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form Filter
open scoped Topology
open Algsuperdiff.Frozen.Assumptions

namespace IntermittentField

variable {d : ℕ} [NeZero d]

private theorem ivderiv_eventually_pos {t : ℝ} (ht : 0 < t) : ∀ᶠ s in 𝓝 t, 0 < s :=
  lt_mem_nhds ht

private theorem ivderiv_hasDerivAt_R (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ivderiv_w e ω) (ivderiv_R ω ht (ivderiv_grad e ω t)) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  obtain ⟨K, -, hK⟩ := ivderiv_R_bound ω ht
  have hcont : Continuous (ivderiv_R ω ht) := (LinearMap.mkContinuous (ivderiv_R ω ht) K hK).continuous
  have hc : Tendsto (fun s ↦ ivderiv_R ω ht (ivderiv_grad e ω s)) (𝓝[≠] t)
      (𝓝 (ivderiv_R ω ht (ivderiv_grad e ω t))) :=
    ((hcont.continuousAt.comp (ivderiv_continuousAt_grad e ω ht)).tendsto).mono_left
      nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ivderiv_eventually_pos ht)] with s hst hs
  rw [slope_def_module, ivderiv_w_sub e ω hs ht, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.2 hst), one_smul]

/-- The derivative `u̇^t = L_t^{-1}(∇u^t)` (the paper's `u̇^t`, 07:71). -/
theorem ivderiv_dot_eq (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) :
    ivderiv_dot e ω t = ivderiv_R ω ht (ivderiv_grad e ω t) :=
  (ivderiv_hasDerivAt_R e ω ht).deriv

/-- Step 1 of Theorem 3.1(a): `t ↦ u^t - ℓ_e ∈ H¹₀(D)` is differentiable on `(0, ∞)` with derivative
`ivderiv_dot`. -/
theorem ivderiv_hasDerivAt (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ivderiv_w e ω) (ivderiv_dot e ω t) t :=
  (ivderiv_dot_eq e ω ht).symm ▸ ivderiv_hasDerivAt_R e ω ht

/-- `L_t u̇^t = Δu^t` in weak form: `∫ a_t ∇u̇^t · ∇φ = -∫ ∇u^t · ∇φ` for `φ ∈ H¹₀(D)`, with
`a_t = t I + k_0`. -/
theorem ivderiv_weak (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t)
    (φ : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
    (∫ x in cube (0 : Vec d) 0, vecDot (matVecMul (coeffField t 0 ω x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ivderiv_dot e ω t)) x))
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x)) =
      -∫ x in cube (0 : Vec d) 0, vecDot (hilbertVectorL2ToVectorL2 (ivderiv_grad e ω t) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x) := by
  have h := ((eq_solution_iff _ (cube_isDomain 0 0) _
    (coeffField_isUniformlyElliptic ht 0 ω (cube_isDomain 0 0).2.1) 0 _
    (ivderiv_R ω ht (ivderiv_grad e ω t))).1 rfl) φ
  rw [ivderiv_dot_eq e ω ht]
  have h0 : ∀ y : Vec d, 0 + y = y := zero_add
  simp only [h0] at h
  convert h using 4

private theorem ivderiv_X_zero : ivderiv_X (0 : Vec d) = 0 := by
  rw [ivderiv_X, show HilbertVec.ofVec (0 : Vec d) = 0 from map_zero (HilbertVec.ofVecL d), map_zero]

/-- The resolvent identity for `L^{-1}`: `L_s^{-1} f = L_t^{-1}(f + (s - t) ∇(L_s^{-1} f))`. -/
private theorem ivderiv_R_shift (ω : ℤ → ShellField d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (f : HilbertVectorL2 (cube (0 : Vec d) 0)) :
    ivderiv_R ω hs f = ivderiv_R ω ht
      (f + (s - t) • ZeroTraceSobolev.gradient (ivderiv_R ω hs f)) := by
  have h := ivderiv_S_shift ω hs ht 0 (hilbertVectorL2ToVectorL2 f)
  rw [ivderiv_X_zero, zero_add] at h
  show ivderiv_S ω hs 0 (hilbertVectorL2ToVectorL2 f) =
    ivderiv_S ω ht 0 (hilbertVectorL2ToVectorL2 (f + (s - t) • ZeroTraceSobolev.gradient
      (ivderiv_S ω hs 0 (hilbertVectorL2ToVectorL2 f))))
  rw [map_add, map_smul]
  exact h

/-- `t ↦ u̇^t` is continuous on `(0, ∞)`. -/
theorem ivderiv_continuousAt_dot (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (ivderiv_dot e ω) t := by
  obtain ⟨K, hK0, hK⟩ := ivderiv_R_bound ω ht
  have hdot : ivderiv_dot e ω =ᶠ[𝓝 t] fun s ↦ if h : 0 < s then
      ivderiv_R ω h (ivderiv_grad e ω s) else 0 := by
    filter_upwards [ivderiv_eventually_pos ht] with s hs
    simp only [hs, dite_true]
    exact ivderiv_dot_eq e ω hs
  refine ContinuousAt.congr ?_ hdot.symm
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simp only [ht, dite_true]
  rw [← ivderiv_dot_eq e ω ht]
  have hg := tendsto_iff_norm_sub_tendsto_zero.1 (ivderiv_continuousAt_grad e ω ht)
  have hb : Tendsto (fun s : ℝ ↦ K * (‖ivderiv_grad e ω s - ivderiv_grad e ω t‖ +
      |s - t| * (4 * ‖ivderiv_grad e ω t‖ / t))) (𝓝 t) (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ ↦ |s - t| * (4 * ‖ivderiv_grad e ω t‖ / t)) (𝓝 t) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := t))).abs.mul_const
        (4 * ‖ivderiv_grad e ω t‖ / t)).tendsto t
    simpa using (hg.add h2).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
  filter_upwards [ivderiv_eventually_near ht] with s ⟨hs, hst⟩
  simp only [hs, dite_true]
  rw [ivderiv_dot_eq e ω ht]
  set z := ivderiv_R ω hs (ivderiv_grad e ω s) with hz
  have hshift := ivderiv_R_shift ω hs ht (ivderiv_grad e ω s)
  have key : z - ivderiv_R ω ht (ivderiv_grad e ω t) = ivderiv_R ω ht
      ((ivderiv_grad e ω s - ivderiv_grad e ω t) + (s - t) • ZeroTraceSobolev.gradient z) := by
    calc z - ivderiv_R ω ht (ivderiv_grad e ω t) = ivderiv_R ω ht
          (ivderiv_grad e ω s + (s - t) • ZeroTraceSobolev.gradient z) -
          ivderiv_R ω ht (ivderiv_grad e ω t) := by rw [← hshift]
      _ = _ := by rw [← map_sub]; congr 1; abel
  rw [key]
  have hz1 : ‖ZeroTraceSobolev.gradient z‖ ≤ 4 * ‖ivderiv_grad e ω t‖ / t := by
    have h1 := ivderiv_R_energy ω hs (ivderiv_grad e ω s)
    have h2 := ivderiv_grad_le e ω hs ht hst
    have h3 : t / 2 ≤ s := by linarith [(abs_le.1 hst).1]
    calc ‖ZeroTraceSobolev.gradient z‖ ≤ ‖ivderiv_grad e ω s‖ / s := h1
      _ ≤ (2 * ‖ivderiv_grad e ω t‖) / (t / 2) :=
        div_le_div₀ (by positivity) h2 (by positivity) h3
      _ = _ := by field_simp; ring
  refine (hK _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)).trans_eq (by ring)

/-- Step 1 of Theorem 3.1(a): `t ↦ u^t - ℓ_e ∈ H¹₀(D)` is `C¹` on `(0, ∞)`. -/
theorem ivderiv_contDiffOn (e : Vec d) (ω : ℤ → ShellField d) :
    ContDiffOn ℝ 1 (ivderiv_w e ω) (Set.Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht ↦ (ivderiv_hasDerivAt e ω ht).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), contDiffOn_zero.2 fun t ht ↦ ?_⟩
  exact (ivderiv_continuousAt_dot e ω ht).continuousWithinAt

end IntermittentField
