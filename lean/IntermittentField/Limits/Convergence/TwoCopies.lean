module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # The `L²` estimate from two independent copies

`06-genealogy.tex:61` ((e.gen.square)). Let `B θ ω` be a random element of `E` depending on a
"point" `θ` (law `ρ`) and on the shells `ω` (law `P`). Given `θ`, the tuple `B θ ·` and its copy
`B θ ·` computed from an independent copy of the shells are independent with the same law `π_θ`, so
that `E|π_θ f - t|² = E[f(B) f(B')] - 2 t E[f(B)] + t²`. Consequently, if the law of `B` converges
to `π` and the law of the pair `(B, B')` to `π ⊗ π`, then `E|π_θ f - π f|² → 0`. -/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace IntermittentField

/-- **The `L²` estimate from two copies** ((e.gen.square), 06:61). Let `ρ N`, `P N` be probability
measures on `Θ N`, `Ω N` and `B N : Θ N → Ω N → E` jointly almost measurable. If `E g(B) → ∫ g dπ`
for bounded continuous `g` on `E` and `E g(B, B') → ∫ g d(π ⊗ π)` for bounded continuous `g` on
`E × E` (where `B` and `B'` are computed at the same `θ` from two independent copies of `ω`), then
for every bounded continuous `f`, `∫ (∫ f(B θ ω) dP - ∫ f dπ)² dρ → 0`. -/
theorem cvlaw_l2_of_twoCopies {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Θ Ω : ℕ → Type*} [∀ N, MeasurableSpace (Θ N)]
    [∀ N, MeasurableSpace (Ω N)] (ρ : ∀ N, Measure (Θ N)) (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (ρ N)] [∀ N, IsProbabilityMeasure (P N)]
    (B : ∀ N, Θ N → Ω N → E)
    (hB : ∀ N, AEMeasurable (fun z : Θ N × Ω N ↦ B N z.1 z.2) ((ρ N).prod (P N)))
    (π : Measure E) [IsProbabilityMeasure π]
    (h₁ : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ θ, ∫ ω, g (B N θ ω) ∂P N ∂ρ N) atTop
      (𝓝 (∫ x, g x ∂π)))
    (h₂ : ∀ g : (E × E) →ᵇ ℝ, Tendsto (fun N ↦ ∫ θ, ∫ ω, ∫ ω', g (B N θ ω, B N θ ω') ∂P N ∂P N ∂ρ N)
      atTop (𝓝 (∫ z, g z ∂π.prod π)))
    (f : E →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ θ, (∫ ω, f (B N θ ω) ∂P N - ∫ x, f x ∂π) ^ 2 ∂ρ N) atTop (𝓝 0) := by
  set t : ℝ := ∫ x, f x ∂π with ht
  let a : ∀ N, Θ N → ℝ := fun N θ ↦ ∫ ω, f (B N θ ω) ∂P N
  have hfm : Measurable (f : E → ℝ) := f.continuous.measurable
  have ham : ∀ N, AEStronglyMeasurable (a N) (ρ N) := fun N ↦
    ((hfm.comp_aemeasurable (hB N)).aestronglyMeasurable).integral_prod_right'
  have hab : ∀ N θ, |a N θ| ≤ ‖f‖ := fun N θ ↦ by
    have := norm_integral_le_of_norm_le_const (μ := P N) (f := fun ω ↦ f (B N θ ω))
      (C := ‖f‖) (Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
    simpa using this
  have hai : ∀ N, Integrable (a N) (ρ N) := fun N ↦
    Integrable.of_bound (ham N) ‖f‖ (Eventually.of_forall fun θ ↦ by
      simpa [Real.norm_eq_abs] using hab N θ)
  have ha2 : ∀ N, Integrable (fun θ ↦ a N θ ^ 2) (ρ N) := fun N ↦
    Integrable.of_bound ((ham N).pow 2) (‖f‖ ^ 2) (Eventually.of_forall fun θ ↦ by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hab N θ) 2)
  -- the pair functional
  let G : (E × E) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ f z.1 * f z.2) (by fun_prop) (‖f‖ * ‖f‖) fun z ↦ by
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _)
        (norm_nonneg _)
  have hsq : ∀ N θ, a N θ ^ 2 = ∫ ω, ∫ ω', G (B N θ ω, B N θ ω') ∂P N ∂P N := fun N θ ↦ by
    have : ∀ ω, ∫ ω', G (B N θ ω, B N θ ω') ∂P N = f (B N θ ω) * a N θ := fun ω ↦ by
      simp only [G, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact integral_const_mul _ _
    simp only [this]
    rw [integral_mul_const, sq]
  have hexp : ∀ N, ∫ θ, (a N θ - t) ^ 2 ∂ρ N
      = ∫ θ, a N θ ^ 2 ∂ρ N - 2 * t * ∫ θ, a N θ ∂ρ N + t ^ 2 := fun N ↦ by
    have : ∀ θ, (a N θ - t) ^ 2 = a N θ ^ 2 - 2 * t * a N θ + t ^ 2 := fun θ ↦ by ring
    have h3 : Integrable (fun θ ↦ a N θ ^ 2 - 2 * t * a N θ) (ρ N) :=
      (ha2 N).sub ((hai N).const_mul _)
    simp only [this]
    rw [integral_add h3 (integrable_const _), integral_sub (ha2 N) ((hai N).const_mul _),
      integral_const_mul]
    simp
  have hlim2 : Tendsto (fun N ↦ ∫ θ, a N θ ^ 2 ∂ρ N) atTop (𝓝 (t ^ 2)) := by
    have := h₂ G
    have e : ∫ z, G z ∂π.prod π = t ^ 2 := by
      simp only [G, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [integral_prod_mul, ht, sq]
    rw [e] at this
    simpa only [hsq] using this
  have hlim1 : Tendsto (fun N ↦ ∫ θ, a N θ ∂ρ N) atTop (𝓝 t) := h₁ f
  have h4 := (hlim2.sub (hlim1.const_mul (2 * t))).add_const (t ^ 2)
  rw [show t ^ 2 - 2 * t * t + t ^ 2 = 0 by ring] at h4
  exact h4.congr fun N ↦ (hexp N).symm

end IntermittentField
