module

public import AnomalousScaling.Root.Defs.Canonical
import Mathlib.Tactic.Linarith

/-!
# Threshold gain from the parent marked scale

The separation of the parent and child thresholds in (e.root.thr),
`sections/07-root.tex:356–359`.
-/

public section

namespace AnomalousScaling.Root

/-- At every scale below the child, the parent scale contributes its own discount
to the parent threshold. Any additional marked scales can only increase the gain. -/
theorem countThreshold_add_parent_le {ε₀ : ℝ} (hε : 0 ≤ ε₀) {h : ℕ} {T : Finset ℤ}
    {l₀ l₁ i : ℤ} (hparent : l₀ ∈ T) (hgap : (h : ℤ) ≤ l₀ - l₁) (hlt : l₁ < l₀)
    (hi : i ≤ l₁) :
    countThreshold ε₀ h T l₁ i + ε₀ * (3 : ℝ) ^ (-((l₀ - i : ℤ) : ℝ) / 8) ≤
      countThreshold ε₀ h T l₀ i := by
  let S := T.filter (fun l ↦ i + h ≤ l ∧ l ≤ l₁)
  let P := T.filter (fun l ↦ i + h ≤ l ∧ l ≤ l₀)
  let w : ℤ → ℝ := fun l ↦ (3 : ℝ) ^ (-((l - i : ℤ) : ℝ) / 8)
  have hn : l₀ ∉ S := fun hm ↦ (not_le_of_gt hlt) (Finset.mem_filter.1 hm).2.2
  have hsub : insert l₀ S ⊆ P := by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact Finset.mem_filter.2 ⟨hparent, by omega, le_rfl⟩
    · obtain ⟨hlT, hh, hs⟩ := Finset.mem_filter.1 hl
      exact Finset.mem_filter.2 ⟨hlT, hh, hs.trans hlt.le⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub
    (fun l _ _ ↦ Real.rpow_nonneg zero_le_three _)
  rw [Finset.sum_insert hn] at hsum
  change ε₀ * (1 + ∑ l ∈ S, w l) + ε₀ * w l₀ ≤ ε₀ * (1 + ∑ l ∈ P, w l)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hsum]) hε

end AnomalousScaling.Root
