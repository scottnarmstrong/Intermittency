module

public import AnomalousScaling.Frozen.Defs.solutionZeroTrace

/-! # The `L²(D; ℝ^d)` pairing as an integral of `vecDot` -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form

namespace IntermittentField

variable {d : ℕ} {U : Set (Vec d)}

/-- On `L²(U; ℝ^d)` the inner product is `∫ vecDot`. -/
theorem ivderiv_inner_eq (F G : HilbertVectorL2 U) :
    inner ℝ F G = ∫ x in U, vecDot (hilbertVectorL2ToVectorL2 F x) (hilbertVectorL2ToVectorL2 G x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 F, coeFn_hilbertVectorL2ToVectorL2 G] with x h1 h2
  rw [h1, h2, HilbertVec.inner_def]

/-- `‖F‖² = ∫_U |F|²`. -/
theorem ivderiv_norm_sq (F : HilbertVectorL2 U) :
    ‖F‖ ^ 2 = ∫ x in U, vecNormSq (hilbertVectorL2ToVectorL2 F x) := by
  rw [← real_inner_self_eq_norm_sq, ivderiv_inner_eq]
  rfl

/-- Cauchy–Schwarz: `|∫_U F · G| ≤ ‖F‖ ‖G‖`. -/
theorem ivderiv_abs_integral_le (F G : HilbertVectorL2 U) :
    |∫ x in U, vecDot (hilbertVectorL2ToVectorL2 F x) (hilbertVectorL2ToVectorL2 G x)| ≤
      ‖F‖ * ‖G‖ := by
  rw [← ivderiv_inner_eq]
  exact abs_real_inner_le_norm F G

end IntermittentField
