module

public import AnomalousScaling.Ext.Tree.PressureRange

/-! # Restricting pressure-range estimates to the order-two range -/

public section

open AnomalousScaling

namespace QuenchedIntermittency

/-- Keep the molecular ceiling and disorder threshold when specializing an
estimate to the admissible range. -/
theorem qwindow_restrict_molecular_order {κ c : ℝ} {P Q : ℝ → ℝ → ℝ → Prop}
    (h : ∀ R ≥ (0 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ → P R γ p)
    (hPQ : ∀ {R γ p : ℝ}, 2 ≤ p → P R γ p → Q R γ p) :
    ∀ R ≥ (0 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ → Q R γ p := by
  intro R hR
  obtain ⟨γ₀, hγ₀, H⟩ := h R hR
  exact ⟨γ₀, hγ₀, fun hr ↦ hPQ hr.2.2.1 (H (admissibleRange_subset_pressureRange κ c γ₀ hr))⟩

/-- Keep the window constant and the order threshold as well as the
molecular and disorder thresholds when specializing an estimate. -/
theorem qwindow_restrict_window_order {κ : ℝ} {P Q : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ R ≥ (0 : ℝ),
      ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ → P C R γ p)
    (hPQ : ∀ {C R γ p : ℝ}, 2 ≤ p → P C R γ p → Q C R γ p) :
    ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ R ≥ (0 : ℝ),
      ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ → Q C R γ p := by
  obtain ⟨C, hC, c₀, hc₀, H⟩ := h
  exact ⟨C, hC, c₀, hc₀, fun c hc ↦ qwindow_restrict_molecular_order (H c hc) hPQ⟩

/-- The order restriction for window estimates with a lower bound on
the coefficient in the normalized size. -/
theorem qwindow_restrict_order_with_coefficient {κ : ℝ}
    {P Q : ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ),
      ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ R ≥ (0 : ℝ),
      ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ → P Cδ C R γ p)
    (hPQ : ∀ {Cδ C R γ p : ℝ}, 2 ≤ p → P Cδ C R γ p → Q Cδ C R γ p) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ),
      ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∀ R ≥ (0 : ℝ),
      ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ → Q Cδ C R γ p := by
  obtain ⟨D, hD, H⟩ := h
  exact ⟨D, hD, fun Cδ hδ ↦ qwindow_restrict_window_order (H Cδ hδ) hPQ⟩

/-- The order restriction when the order cap is fixed together with the
scale-comparison constant. -/
theorem qwindow_restrict_near_order {κ : ℝ} {P Q : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ R ≥ (0 : ℝ),
      ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ → P C R γ p)
    (hPQ : ∀ {C R γ p : ℝ}, 2 ≤ p → P C R γ p → Q C R γ p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ R ≥ (0 : ℝ),
      ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ → Q C R γ p := by
  obtain ⟨c, C, hc, hc₁, hC, H⟩ := h
  exact ⟨c, C, hc, hc₁, hC, qwindow_restrict_molecular_order H hPQ⟩

end QuenchedIntermittency
