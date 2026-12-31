module

public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.Probability.Process.Filtration

/-! # `augmentedFiltration`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:337`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The filtration `σ(Y_s : s ≤ t)` of a process, augmented by the `P`-null sets of `mΩ` (the
convention used throughout). -/
def augmentedFiltration (P : Measure Ω) {β : Type*} [MeasurableSpace β] (Y : ℝ≥0 → Ω → β)
    (hY : ∀ t, Measurable (Y t)) : Filtration ℝ≥0 mΩ where
  seq t := (⨆ s ≤ t, MeasurableSpace.comap (Y s) inferInstance) ⊔
    MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}
  mono' _ _ hst := by
    refine sup_le_sup_right ?_ _
    exact iSup₂_mono' fun s hs => ⟨s, hs.trans hst, le_rfl⟩
  le' _ := sup_le (iSup₂_le fun s _ => (hY s).comap_le)
    (MeasurableSpace.generateFrom_le fun _ hs => hs.1)

end MatrixChaos
