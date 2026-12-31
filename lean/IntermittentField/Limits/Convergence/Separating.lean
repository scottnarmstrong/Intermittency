module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.Bounded.Star

/-! # Convergence in law from a separating subalgebra and tightness

A tight sequence of probability measures on a finite-dimensional space converges weakly to a
probability measure `ν` as soon as the integrals of the elements of a subalgebra of the bounded
continuous functions that separates points converge to those against `ν` (Mathlib's Prokhorov
theorem and the separating-subalgebra uniqueness theorem). -/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Convergence in law from a separating subalgebra.** Let `μ N` be a tight sequence of
probability measures and `ν` a probability measure. If a subalgebra `A` of the bounded
continuous functions separates points and `∫ g dμ N → ∫ g dν` for all `g ∈ A`, then the same
holds for every bounded continuous function. -/
theorem cvlaw_of_separating (μ : ℕ → Measure E) (ν : Measure E)
    [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (htight : IsTightMeasureSet (Set.range μ)) (A : Subalgebra ℝ (E →ᵇ ℝ))
    (hsep : ∀ x y : E, x ≠ y → ∃ g ∈ A, g x ≠ g y)
    (hA : ∀ g ∈ A, Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)))
    (g : E →ᵇ ℝ) : Tendsto (fun N ↦ ∫ x, g x ∂μ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  let A' : StarSubalgebra ℝ (E →ᵇ ℝ) :=
    { A with
      star_mem' := fun {a} ha ↦ by
        have : star a = a := by ext x; simp
        rwa [this] }
  have hsep' : (A'.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨g, hg, hne⟩ := hsep x y hxy
    exact ⟨_, ⟨g.toContinuousMap, ⟨g, hg, rfl⟩, rfl⟩, hne⟩
  have key := ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ
    (μ := fun N ↦ (⟨μ N, inferInstance⟩ : ProbabilityMeasure E)) (𝓕 := atTop)
    htight (μ₀ := ⟨ν, inferInstance⟩) hsep' hA
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 key) g

end IntermittentField
