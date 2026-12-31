module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Lower moment bounds for centred perturbations of a unit vector. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace AZCondensed.Fresh.Multiplier

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → E}

/-- Proposition 4.5 (moment lower). Jensen's lower bounds for the norm and exponential moments of a
centred random perturbation. -/
theorem one_le_integral_norm_add_rpow_and_exp {p : ℝ} (hp : 1 ≤ p)
    {η : E} (hη : ‖η‖ = 1) (hX : Integrable X μ) (hc : ∫ ω, X ω ∂μ = 0)
    (hn : Integrable (fun ω ↦ ‖η + X ω‖ ^ p) μ)
    (he : Integrable (fun ω ↦ Real.exp (p * ⟪η, X ω⟫_ℝ)) μ) :
    1 ≤ (∫ ω, ‖η + X ω‖ ^ p ∂μ) ∧
    1 ≤ (∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ) := by
  let a (ω : Ω) := ⟪η, X ω⟫_ℝ
  have ha : Integrable a μ := (innerSL ℝ η).integrable_comp hX
  have haz : ∫ ω, a ω ∂μ = 0 := by
    change (∫ ω, ⟪η, X ω⟫_ℝ ∂μ) = _
    rw [integral_inner hX, hc, inner_zero_right]
  have hi : Integrable (fun ω ↦ 1 + p * a ω) μ :=
    (integrable_const 1).add (ha.const_mul p)
  have heq : ∫ ω, 1 + p * a ω ∂μ = 1 := by
    rw [integral_add (integrable_const 1) (ha.const_mul p), integral_const_mul, haz]
    simp
  have hnorm (ω : Ω) : 1 + p * a ω ≤ ‖η + X ω‖ ^ p := by
    have hab := abs_real_inner_le_norm η (η + X ω)
    rw [inner_add_right, real_inner_self_eq_norm_sq, hη, one_pow, one_mul] at hab
    have h' : 1 + a ω ≤ ‖η + X ω‖ := (le_abs_self _).trans hab
    have hr : 1 + p * (‖η + X ω‖ - 1) ≤ (1 + (‖η + X ω‖ - 1)) ^ p :=
      one_add_mul_self_le_rpow_one_add (by linarith [norm_nonneg (η + X ω)]) hp
    rw [show 1 + (‖η + X ω‖ - 1) = ‖η + X ω‖ by ring] at hr
    exact (by nlinarith only [h', show 0 ≤ p by linarith] : 1 + p * a ω ≤
      1 + p * (‖η + X ω‖ - 1)).trans hr
  constructor
  · rw [← heq]
    exact integral_mono hi hn hnorm
  · rw [← heq]
    exact integral_mono hi he fun ω ↦ by
      simpa only [add_comm, a] using Real.add_one_le_exp (p * a ω)

end AZCondensed.Fresh.Multiplier
