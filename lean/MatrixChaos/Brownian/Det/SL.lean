module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Frozen.tensorC_chat_eq_one_and_tensorH_chat_eq_zero

/-! # The determinant of `𝐅`

Transposition turns `𝐅` into a left-ordered Euler limit, whose determinant is one at every
fixed time since `h(Ĉ) = 0`; a continuous version then has determinant one at all times. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Brownian

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Almost surely every continuous version of `𝐅` has determinant one at all times. -/
theorem ae_forall_det_brownianSL_eq_one (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG)) :
    ∀ᵐ ω ∂P, ∀ t, (Y t ω).det = 1 := by
  refine ae_forall_det_of_continuousVersion hY continuous_const fun t => ?_
  have h := ae_det_dyadicLimit hd (hG.transpose hd) 1 t
    (tendstoInL2_eulerProduct_transpose_brownianSL hG t)
  simpa only [det_transpose, tensorC_chat_eq_one_and_tensorH_chat_eq_zero.2,
    mul_zero, zero_mul, neg_zero, zero_div, Real.exp_zero] using h

end MatrixChaos.Brownian
