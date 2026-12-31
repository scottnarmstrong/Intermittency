module

public import IntermittentField.Zero.Transfer.Moments
public import IntermittentField.Zero.Transfer.Core
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Transfer of limits for bounded continuous functions (09:6)

For bounded continuous `g`, closeness in probability and tightness of `Z N` suffice for
`E g(Z N) → L g` to transfer to `E g(Z₀ N) → L g`. (The `L^q`-close version for continuous `g` of
polynomial growth is `zlim_tendsto_of_moment_close`.)
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)] (Z Z₀ : ∀ N, Ω N → E)

/-- **Bounded continuous test functions** (09:6): if `Z N - Z₀ N → 0` in probability, `Z N` is
tight and `E g(Z N) → L g` for all bounded continuous `g`, then `E g(Z₀ N) → L g`. -/
theorem zlim_tendsto_bcf_of_moment_close
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (μ N))
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ μ N {ω | ε ≤ ‖Z N ω - Z₀ N ω‖}) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop,
      μ N {ω | R < ‖Z N ω‖} ≤ ENNReal.ofReal ε)
    (L : (E → ℝ) → ℝ)
    (hlim : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ ω, g (Z N ω) ∂μ N) atTop (𝓝 (L g))) :
    ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ ω, g (Z₀ N ω) ∂μ N) atTop (𝓝 (L g)) := by
  intro g
  have hD := zlim_lintegral_sub_tendsto_zero_bcf μ Z Z₀ hZ hZ₀ hprob htight g
  have hint : ∀ {W : ∀ N, Ω N → E}, (∀ᶠ N in atTop, AEMeasurable (W N) (μ N)) →
      ∀ᶠ N in atTop, Integrable (fun ω ↦ g (W N ω)) (μ N) := fun hW ↦ by
    filter_upwards [hW] with N hN
    exact Integrable.of_bound (g.continuous.measurable.comp_aemeasurable hN).aestronglyMeasurable
      ‖g‖ (Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)
  exact zlim_tendsto_integral_of_lintegral_sub (hint hZ) (hint hZ₀) hD (hlim g)

end IntermittentField
