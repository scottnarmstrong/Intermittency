module

public import IntermittentField.Corollaries.LLN.Samp
import IntermittentField.Corollaries.LLN.Avg
import Mathlib.MeasureTheory.Integral.Prod

/-! # Expectations against the law of the sampled cells (Corollary 3.12(a), `06:154`)

For `a y ω` real, an integral of `a(q₁, ω) a(q₂, ω)` against `π ⊗ P` with `π` the law of the sampled cells of
`llnTree` is the average over the pairs of cells of the integrals of `a y₁ a y₂` against `P`, and these are
integrable. -/

public section

open MeasureTheory AnomalousScaling

namespace IntermittentField.Corollaries.LLN

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The integral against the product of the law of the sampled cells and `P`. -/
theorem integral_prod_llnPi {m n : ℤ} (h : n < m - 2) {π : PMF (Fin 3 → Fin d → ℤ)}
    (hπ : (llnTree d m n h).IsSamplingLaw π) {P : Measure Ω} [SFinite P] (a : (Fin d → ℤ) → Ω → ℝ)
    (hint : Integrable (fun p : (Fin 3 → Fin d → ℤ) × Ω ↦ a (p.1 1) p.2 * a (p.1 2) p.2)
      (π.toMeasure.prod P)) :
    (∀ y₁ ∈ (finite_cellIndex d n (m - 2)).toFinset, ∀ y₂ ∈ (finite_cellIndex d n (m - 2)).toFinset,
      Integrable (fun ω ↦ a y₁ ω * a y₂ ω) P) ∧
    ∫ p, a (p.1 1) p.2 * a (p.1 2) p.2 ∂π.toMeasure.prod P =
      (((finite_cellIndex d n (m - 2)).toFinset.card : ℝ) ^ 2)⁻¹ *
        ∑ y₁ ∈ (finite_cellIndex d n (m - 2)).toFinset,
          ∑ y₂ ∈ (finite_cellIndex d n (m - 2)).toFinset, ∫ ω, a y₁ ω * a y₂ ω ∂P := by
  classical
  have hmem : ∀ y, y ∈ (finite_cellIndex d n (m - 2)).toFinset ↔ y ∈ cellIndex d n (m - 2) :=
    fun y ↦ Set.Finite.mem_toFinset _
  have hne : ∀ y₁ ∈ (finite_cellIndex d n (m - 2)).toFinset, ∀ y₂ ∈ (finite_cellIndex d n (m - 2)).toFinset,
      π ![0, y₁, y₂] ≠ 0 := fun y₁ h₁ y₂ h₂ ↦ by
    rw [llnPi_apply h hπ, ite_eq_left ⟨rfl, (hmem _).1 h₁, (hmem _).1 h₂⟩]
    exact pow_ne_zero _ (pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by simp)))
  refine ⟨fun y₁ h₁ y₂ h₂ ↦ integrable_slice π hint (hne y₁ h₁ y₂ h₂), ?_⟩
  rw [integral_prod _ hint, PMF.integral_eq_tsum _ _ hint.integral_prod_left]
  exact tsum_llnPi h hπ fun q ↦ ∫ ω, a (q 1) ω * a (q 2) ω ∂P

end IntermittentField.Corollaries.LLN
