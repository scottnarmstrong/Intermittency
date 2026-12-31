module

public import SpontaneousStochasticity.Ergodic.Maximal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # A common event for small orbit averages of approximation errors -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : (Fin d → ℤ) → Ω → Ω}

/-- At any of a countable family of positive error tolerances, almost every
sample admits arbitrarily late approximations whose errors are small on
every centered cube. -/
theorem ae_latticeCube_approximation_error
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hadd : ∀ z y ω, τ (z + y) ω = τ z (τ y ω))
    {H : ℕ → Ω → ℝ≥0∞} (hH : ∀ m, Measurable (H m))
    (hsmall : Tendsto (fun m => ∫⁻ ω, H m ω ∂μ) atTop (𝓝 0))
    {a : ℕ → ℝ≥0∞} (ha : ∀ k, a k ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ k M : ℕ, ∃ m ≥ M, ∀ n : ℕ,
      (∑ z ∈ latticeCube (0 : Fin d → ℤ) n, H m (τ z ω)) ≤
        a k * (↑(latticeCube (0 : Fin d → ℤ) n).card : ℝ≥0∞) := by
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun M => ?_
  let B : Set Ω := {ω | ¬ ∃ m ≥ M, ∀ n : ℕ,
    (∑ z ∈ latticeCube (0 : Fin d → ℤ) n, H m (τ z ω)) ≤
      a k * (↑(latticeCube (0 : Fin d → ℤ) n).card : ℝ≥0∞)}
  have hB (m : ℕ) (hm : M ≤ m) : B ⊆ {ω | ∃ n : ℕ,
      a k * (↑(latticeCube (0 : Fin d → ℤ) n).card : ℝ≥0∞) <
        ∑ z ∈ latticeCube (0 : Fin d → ℤ) n, H m (τ z ω)} := by
    intro ω hω
    by_contra hbad
    exact hω ⟨m, hm, fun n => le_of_not_gt fun hn => hbad ⟨n, hn⟩⟩
  have hbound : ∀ᶠ m in atTop, a k * μ B ≤ (8 : ℝ≥0∞) ^ d * ∫⁻ ω, H m ω ∂μ := by
    filter_upwards [eventually_ge_atTop M] with m hm
    exact (mul_le_mul_right (measure_mono (hB m hm)) _).trans
      (latticeCube_maximal_weak hτ hadd (hH m) (a k))
  have hlim : Tendsto (fun m => (8 : ℝ≥0∞) ^ d * ∫⁻ ω, H m ω ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hsmall (Or.inr (by finiteness))
  have hzero : a k * μ B = 0 := le_antisymm (ge_of_tendsto hlim hbound) bot_le
  exact ae_iff.2 ((mul_eq_zero.mp hzero).resolve_left (ha k))

end SpontaneousStochasticity.Ergodic
