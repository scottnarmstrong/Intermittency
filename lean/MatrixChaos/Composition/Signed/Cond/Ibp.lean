module

public import MatrixChaos.Composition.Signed.Cond.Smoothing
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.funPairing
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Signed.Cond.Measurable
import MatrixChaos.Composition.Signed.Cond.Smooth
import MatrixChaos.Composition.Signed.Ibp.Basic
import MatrixChaos.Composition.Signed.Ibp.Bridge

/-! # Integration by parts against the Gaussian smoothing

`sections/07-pf-composition.tex:28` (last two sentences): by Fubini's theorem and the integration by
parts of (i) for `Y_s(· - z)`, `∫ (𝖯_τ Φ)(y) : E_s(y) dy = -∫ Y_s(y) · (𝖯_τ div Φ)(y) dy`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The Jacobian of a translate is the translate of the Jacobian. -/
theorem jacobian_comp_add_right (f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (a x : EuclideanSpace ℝ (Fin d)) :
    jacobian (fun w => f (w + a)) x = jacobian f (x + a) := by
  simp only [jacobian, fderiv_comp_add_right]

/-- A continuous function of compact support is bounded and vanishes outside a ball. -/
theorem exists_bound_of_hasCompactSupport {f : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) :
    ∃ B R : ℝ, (∀ x, ‖f x‖ ≤ B) ∧ ∀ x, R < ‖x‖ → f x = 0 := by
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hs
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨B, R, hB, fun x hx => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
  have := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- The divergence `∑_i ∂_i Φ_ij` of a `C¹` matrix field with compact support is continuous with
compact support. -/
theorem continuous_hasCompactSupport_trace_jacobian
    {Φ : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ∀ i j, ContDiff ℝ 1 (Φ i j))
    (hc : ∀ i j, HasCompactSupport (Φ i j)) (j : Fin d) :
    Continuous (fun x => (jacobian (fun z i => Φ i j z) x).trace) ∧
      HasCompactSupport (fun x => (jacobian (fun z i => Φ i j z) x).trace) := by
  have e : ∀ x, (jacobian (fun z i => Φ i j z) x).trace =
      ∑ i, fderiv ℝ (Φ i j) x (EuclideanSpace.single i 1) := fun x => by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact jacobian_apply_of_differentiableAt (Y := fun z i => Φ i j z)
      (differentiableAt_pi.2 fun i => (hΦ i j).differentiable one_ne_zero x) i i
  simp only [e]
  exact ⟨continuous_finsetSum _ fun i _ =>
      ((hΦ i j).continuous_fderiv one_ne_zero).clm_apply continuous_const,
    by
      have := Finset.sum_induction (fun i => fun x => fderiv ℝ (Φ i j) x (EuclideanSpace.single i 1))
        (s := Finset.univ) (fun f : EuclideanSpace ℝ (Fin d) → ℝ => HasCompactSupport f)
        (fun _ _ ha hb => ha.add hb) HasCompactSupport.zero fun i _ => (hc i j).fderiv_apply ℝ _
      simpa [Finset.sum_fn] using this⟩

end MatrixChaos
