module

public import IntermittentField.Exponents.Joining.Window.Expect
public import IntermittentField.Exponents.Joining.WindowB.Meas

/-!
# Joining, Step 1: assembly of (e.ex.window) (08:219–222)

`E F ≤ A c E H + B (P[Gᶜ] + μ[E])` from the pointwise bound `F ≤ A S H` off `Gᶜ ∪ E` and the bound `F ≤ B` everywhere
(`exjwin_assemble`), for `μ = exjLaw M l Q` the law of `(ω, ω')`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem exjwin_assemble (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) {G : Set (ℤ → ShellField d)}
    (hG : MeasurableSet[sigmaGT M l ⊔ sigmaLE M l Qᶜ] G) {c A B a b : ℝ≥0∞} (hA : A ≠ ⊤)
    {S Hf F : (ℤ → ShellField d) → ℝ≥0∞} (hS : Measurable S) (hH : Measurable Hf)
    (hc : ∀ᵐ ω ∂completedLaw M, ω ∈ G →
      condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) S ω ≤ c)
    (E : Set ((ℤ → ShellField d) × (ℤ → ShellField d))) (hGa : completedLaw M Gᶜ ≤ a)
    (hEb : exjLaw M l Q E ≤ b)
    (hpt : ∀ᵐ q ∂exjLaw M l Q, q.1 ∈ G → q ∉ E → F q.1 ≤ A * (S q.1 * Hf q.2))
    (hB : ∀ ω, F ω ≤ B) :
    ∫⁻ ω, F ω ∂M.P.toMeasure ≤ A * (c * ∫⁻ ω, Hf ω ∂M.P.toMeasure) + B * (a + b) := by
  refine (exjwin_expect M l Q hG hA hS hH hc ({q | q.1 ∈ Gᶜ} ∪ E) (F := F) ?_).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
  · filter_upwards [hpt] with q hq
    by_cases hqT : q ∈ ({q | q.1 ∈ Gᶜ} ∪ E : Set _)
    · rw [Set.indicator_of_mem hqT]
      exact (hB q.1).trans le_add_self
    · have h1 : q.1 ∈ G := by_contra fun h ↦ hqT (Or.inl h)
      rw [Set.indicator_of_notMem hqT, add_zero, Set.indicator_of_mem h1]
      exact hq h1 fun h ↦ hqT (Or.inr h)
  · exact exjwin_union_le _ _ (exjLaw_map_fst M l Q) G E
      ((Measure.completion_apply _ _).symm.trans_le hGa) hEb

end IntermittentField
