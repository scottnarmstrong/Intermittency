module

public import SpontaneousStochasticity.Fixed.Depth
import SpontaneousStochasticity.Fixed.UniformDepthTail

/-! # Summing the defect tails over all later scales -/

public section

namespace SpontaneousStochasticity.Fixed

open MeasureTheory
open scoped ENNReal

/-- A stretched-exponential tail for the defect above a deterministic scale
gives the same depth-tail exponent, with a larger prefactor. -/
theorem fixedCutoffDepth_tail_of_scale_tails {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℤ) (α δ : ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (k₀ : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (η : Ω → ℤ → ℝ),
      (∀ k : ℕ, k₀ ≤ k →
        μ {ω | δ * (3 : ℝ) ^ (-α * (k : ℝ)) < η ω (r + (k : ℤ))} ≤
          ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ))))) →
      ∀ k : ℕ, μ {ω | (k : ℕ∞) < fixedCutoffDepth r α δ (η ω)} ≤
        ENNReal.ofReal (C' * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ)))) := by
  obtain ⟨C', hC', h⟩ := exists_fixedCutoffDepth_uniform_tail hc hC k₀
  exact ⟨C', hC', h μ r α δ⟩

end SpontaneousStochasticity.Fixed
