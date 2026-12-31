module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.bK
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import IntermittentField.Corollaries.Wedge.Basic
import MatrixChaos.Frozen.det_brownianSL
import MatrixChaos.Frozen.exists_isContinuousVersion_brownianSL
import MatrixChaos.Frozen.hasLaw_log_wedge_brownianSL
import MatrixChaos.Lengths.Law.Frames

/-! # The limit side of Corollary 3.8: `F_λ` is a.s. invertible, and the law of `log |F e_1 ∧ ⋯ ∧ F e_k|`

Proposition 2.6 of MatrixChaos, transferred to the `EReal`-valued `ENNReal.log ∘ ofReal` (the wedge norm
of an invertible matrix is positive, so no junk value of `Real.log` occurs). -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal BoundedContinuousFunction

namespace IntermittentField.Corollaries.Wedge

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- `ENNReal.log ∘ ofReal` is continuous from `ℝ` to `[-∞, ∞]`. -/
theorem continuous_log_ofReal : Continuous fun x : ℝ ↦ ENNReal.log (ENNReal.ofReal x) :=
  (ENNReal.log_monotone.continuous_of_surjective ENNReal.log_surjective).comp ENNReal.continuous_ofReal

/-- `F_t` has determinant one almost surely (for the chosen representative). -/
theorem ae_det_brownianSL (hd : 2 ≤ d) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (MatrixChaos.brownianSL hG t ω).det = 1 := by
  obtain ⟨Y, hY⟩ := MatrixChaos.exists_isContinuousVersion_brownianSL hG
  filter_upwards [MatrixChaos.det_brownianSL hd hG hY, hY.2.2 t] with ω h1 h2
  rw [← h2]
  exact h1 t

/-- Almost surely, `F_t v ≠ 0` for every `v ≠ 0`. -/
theorem ae_mulVec_ne_zero_brownianSL (hd : 2 ≤ d) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) : ∀ᵐ ω ∂P, ∀ v : Fin d → ℝ, v ≠ 0 → MatrixChaos.brownianSL hG t ω *ᵥ v ≠ 0 := by
  filter_upwards [ae_det_brownianSL hd hG t] with ω h v hv hmv
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero (by rw [h]; exact one_ne_zero) hmv)

/-- The law of `log w(F_t)` on `[-∞, ∞)`: for bounded continuous `g`, the expectation of
`g (log w(F_t))` is its expectation under `𝒩(a_k t, b_k t)`. -/
theorem integral_comp_log_wedge_brownianSL (hd : 2 ≤ d) (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (t : ℝ≥0) (g : EReal →ᵇ ℝ) :
    ∫ ω, g (ENNReal.log (ENNReal.ofReal (MatrixChaos.wedgeNorm
        fun a ↦ MatrixChaos.brownianSL hG t ω *ᵥ e a))) ∂P =
      ∫ x, g (x : EReal) ∂gaussianReal (MatrixChaos.aK d k * t) (MatrixChaos.bK d k * t).toNNReal := by
  have hlaw := (MatrixChaos.hasLaw_log_wedge_brownianSL hd hG hk hkd he t).1
  have hc : Continuous fun x : ℝ ↦ g (x : EReal) := g.continuous.comp continuous_coe_real_ereal
  rw [← hlaw.integral_comp hc.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_det_brownianSL hd hG t] with ω h
  have hpos := MatrixChaos.Lengths.wedgeNorm_mulVec_pos (M := MatrixChaos.brownianSL hG t ω)
    (by rw [h]; exact isUnit_one) he
  rw [ENNReal.log_ofReal_of_pos hpos]
  rfl

end IntermittentField.Corollaries.Wedge
