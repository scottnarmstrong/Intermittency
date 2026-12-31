module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsRadial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Proof of `MatrixChaos.exists_satisfiesK2`: non-vacuity of (K2). The profile is the radial bump
`expNegInvGlue (1/16 - ‖x‖²)`, supported in `B(0, 1/4)` closed, normalized in `L²`. -/

public section

open MeasureTheory

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem exists_satisfiesK2 (_hd : 2 ≤ d) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ ∧ IsRadial φ := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => expNegInvGlue (1 / 16 - ‖x‖ ^ 2)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hψ0 : ∀ x, 1 / 4 < ‖x‖ → ψ x = 0 := fun x hx =>
    expNegInvGlue.zero_of_nonpos (by nlinarith)
  have hsub : tsupport ψ ⊆ Metric.closedBall 0 (1 / 4) :=
    closure_minimal (fun x hx => mem_closedBall_zero_iff.2 (not_lt.1 fun h => hx (hψ0 x h)))
      Metric.isClosed_closedBall
  have hc : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport ψ) hsub
  have hI : 0 < ∫ x, ψ x ^ 2 := by
    refine (hψ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hc.comp_left (g := (· ^ 2)) (zero_pow two_ne_zero)) (fun x => sq_nonneg _) (x := 0) ?_
    exact pow_ne_zero 2 (expNegInvGlue.pos_of_pos (by simp)).ne'
  let c : ℝ := (√(∫ x, ψ x ^ 2))⁻¹
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => c * ψ x
  refine ⟨fun z => κ₀ * ∫ y, φ y * φ (y - z), φ, ⟨hκ₀, contDiff_const.mul hψ, hc.mul_left,
    fun z => mul_nonneg (by positivity) (expNegInvGlue.nonneg _), ?_, ?_, fun _ => rfl⟩,
    fun y z h => by simp only [φ, ψ, h]⟩
  · exact (tsupport_mul_subset_right.trans hsub).trans
      (Metric.closedBall_subset_ball (by norm_num))
  · simp only [φ, c, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hI.le]
    exact inv_mul_cancel₀ hI.ne'

end MatrixChaos.Provider
