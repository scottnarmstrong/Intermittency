module

public import AnomalousScaling.Root.Algebra.Expansion
import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Finite sums with varying expansion index types

The sums of top-cube errors and of edge errors in AZ, sections/07-root.tex:458–460.
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace AnomalousScaling.Root.Algebra.Expansion

/-- Concatenation over a finite set preserves each index and sums the norms. -/
theorem exists_finset_sum {Ω Atom K : Type*} {m : MeasurableSpace Ω}
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω}
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    (S : Finset K) (Y : K → Ω → ℝ≥0∞) {D a : ℕ} (CX : ℝ)
    (profile : ℕ → ℝ≥0∞) (bound : K → ℝ≥0∞ → ℝ≥0∞)
    (h : ∀ k ∈ S, ∃ (ι : Type) (hι : Countable ι),
      let : Countable ι := hι
      ∃ E : Expansion (m := m) ι μ outside countExp error (Y k),
        (∀ j, (E.index j).Admissible D a) ∧ ∀ q, E.norm CX profile q ≤ bound k q) :
    ∃ (ι : Type) (hι : Countable ι),
      let : Countable ι := hι
      ∃ E : Expansion (m := m) ι μ outside countExp error (fun ω ↦ ∑ k ∈ S, Y k ω),
        (∀ j, (E.index j).Admissible D a) ∧
        ∀ q, E.norm CX profile q ≤ ∑ k ∈ S, bound k q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, ⟨fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim, ?_⟩,
      (fun i ↦ i.elim), fun q ↦ ?_⟩
    · exact ae_of_all _ fun ω ↦ by simp
    · simp [norm]
  | insert k S hk ih =>
    obtain ⟨ι, hi, E, hE, hEn⟩ := h k (Finset.mem_insert_self _ _)
    obtain ⟨ι', hi', F, hF, hFn⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    let : Countable ι := hi
    let : Countable ι' := hi'
    let G := E.add F
    refine ⟨ι ⊕ ι', inferInstance, ⟨G.coeff, G.measurable_coeff, G.index, ?_⟩, ?_, ?_⟩
    · simpa only [Finset.sum_insert hk] using G.dominates
    · exact E.admissible_add F hE hF
    · intro q
      change G.norm CX profile q ≤ _
      rw [E.norm_add F, Finset.sum_insert hk]
      exact add_le_add (hEn q) (hFn q)

end AnomalousScaling.Root.Algebra.Expansion
