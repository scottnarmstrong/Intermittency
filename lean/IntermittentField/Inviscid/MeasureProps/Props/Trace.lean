module

public import IntermittentField.Inviscid.MeasureProps.Props.Cone
import IntermittentField.Inviscid.Limit.Dict

/-!
# The `L^p` size of `∫ h dμ` for `h` supported in a set `U` (Step 2 of Theorem 3.1(d))

If `0 ≤ h ≤ 1_U` is continuous, then `|∫ h dμ|` is controlled in `L^p(ℙ)` by the traces `τ^ν(U)` of the
viscous measures: `∫ h dμ` is the `L^p` limit of `A^ν(h)`, which is positive semidefinite of trace
at most `τ^ν(U)` (`ivprop_lp_S_le`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **`L^p` bound for `∫ h dμ`**: for continuous `0 ≤ h ≤ 1_U` and `p ≥ 1`, if
`‖τ^ν(U)‖_{L^p} ≤ ε` for every `ν`, then `‖ |∫ h dμ| ‖_{L^p} ≤ d ε` (with `|·|` the entrywise size). -/
theorem ivprop_lp_S_le (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) {h : Vec d → ℝ} (hh : Continuous h) (hh0 : ∀ x, 0 ≤ h x)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hhU : ∀ x, h x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x)
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ≥0∞}
    (hε : ∀ ν : {v : ℝ // 0 < v}, ivprop_lp M.P.toMeasure p (fun ω ↦ ivmeasA_tau M ν ω U) ≤ ε) :
    ivprop_lp M.P.toMeasure p (fun ω ↦ ENNReal.ofReal (ivprop_S (∫ᵛ x, h x ∂•μ ω))) ≤
      ENNReal.ofReal d * ε := by
  have := ivlim_neBot
  have hp0 : 0 < p := by linarith
  have hpsd := ivprop_ae_mem M hμ hh ivprop_isClosed_posSemidef fun ν ω ↦
    ivprop_A_posSemidef M ν ω hh hh0
  have hZ := ivprop_measurable_Z M hμ hh
  -- the trace of `∫ h dμ`
  have h1 : ivprop_lp M.P.toMeasure p (fun ω ↦ ENNReal.ofReal (∫ᵛ x, h x ∂•μ ω).trace) ≤ ε := by
    refine ivprop_lp_le_of_tendsto (F := Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) hp
      (Y := fun ν ω ↦ ENNReal.ofReal (ivmeasC_A M ν ω h).trace)
      (Z := fun ν ω ↦ ENNReal.ofReal (ivprop_S (ivmeasC_A M ν ω h - ∫ᵛ x, h x ∂•μ ω)))
      (fun ν ↦ ?_) (fun ν ↦ ?_) (fun ν ↦ Eventually.of_forall fun ω ↦ ?_) (fun ν ↦ ?_)
      (ivprop_conv M hμ hh hp0)
    · refine (Measurable.ennreal_ofReal ?_).aemeasurable
      exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp
        ((measurable_pi_apply i).comp (ivmex_measurable_A M ν hh))
    · exact ((ivprop_continuous_S.measurable.comp ((ivmex_measurable_A M ν hh).sub hZ)).ennreal_ofReal).aemeasurable
    · refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      have := ivprop_abs_trace_le_S (∫ᵛ x, h x ∂•μ ω - ivmeasC_A M ν ω h)
      rw [Matrix.trace_sub, ← ivprop_S_neg, neg_sub] at this
      linarith [abs_le.1 this]
    · refine (ivprop_lp_mono hp0 (Eventually.of_forall fun ω ↦ ?_)).trans (hε ν)
      exact ivprop_trace_le M ν ω hh hh0 hU hhU
  calc _ ≤ ivprop_lp M.P.toMeasure p (fun ω ↦ ENNReal.ofReal d * ENNReal.ofReal (∫ᵛ x, h x ∂•μ ω).trace) :=
        ivprop_lp_mono hp0 (hpsd.mono fun ω hω ↦ by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (ivprop_S_le_trace hω))
    _ = ENNReal.ofReal d * ivprop_lp M.P.toMeasure p (fun ω ↦ ENNReal.ofReal (∫ᵛ x, h x ∂•μ ω).trace) :=
        ivprop_lp_const_mul hp0 ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr

end IntermittentField
