module

public import IntermittentField.Limits.Convergence.PolyGrowth
import IntermittentField.Propagation.Law.Cv

/-! # From convergence on `C_c^∞` and moment bounds to the two assertions of Theorem 4.4(2)

If `∫ f dμ_N → ∫ f dν` for `f ∈ C_c^∞` and `∫ ‖x‖^p dμ_N` is eventually bounded for every `p ≥ 2`, then
`∫ g dμ_N → ∫ g dν` for bounded continuous `g`, and for continuous `g` of polynomial growth `g` is
eventually integrable against `μ_N`, integrable against `ν`, and `∫ g dμ_N → ∫ g dν` (`04:184`). -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem pglaw_conv {μ : ℕ → Measure E} {ν : Measure E} [∀ N, IsProbabilityMeasure (μ N)]
    [IsProbabilityMeasure ν]
    (hf : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun N ↦ ∫ x, f x ∂μ N) atTop (𝓝 (∫ x, f x ∂ν)))
    (hmom : ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ N ≤ ENNReal.ofReal C) :
    (∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν))) ∧
    ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable g (μ N)) ∧ Integrable g ν ∧
        Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hpoly : ∀ g : E → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable g (μ N)) ∧ Integrable g ν ∧
        Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
    rintro g hg ⟨Cg, q, hgq⟩
    obtain ⟨C, hC⟩ := hmom (max (max q 0 + 1) 2) (le_max_right _ _)
    refine cvlaw_polyGrowth μ ν hf g hg Cg q hgq ⟨1 + |C|, ?_⟩
    filter_upwards [hC] with N hN
    exact pglaw_moment_low (by positivity) (le_max_left _ _) hN
  refine ⟨fun g ↦ (hpoly g g.continuous ⟨‖g‖, 0, fun x ↦ ?_⟩).2.2, hpoly⟩
  rw [Real.rpow_zero]
  have := g.norm_coe_le_norm x
  rw [Real.norm_eq_abs] at this
  nlinarith [norm_nonneg g]

end IntermittentField
