module

public import LagrangianIntermittency.Frozen.Defs.windowOf

/-! Proof of the theorem `LagrangianIntermittency.windowOf_apply` (`sections/01-statements.tex:362-364`). -/

public section

open Filter
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem windowOf_apply {E : Type*} [TopologicalSpace E] [Zero E] {a b τ : ℝ} {f : ℝ≥0 → E}
    (h : Continuous (fun s : Set.Icc a b ↦ f ((s : ℝ) * τ).toNNReal)) (s : Set.Icc a b) :
    windowOf a b τ f s = f ((s : ℝ) * τ).toNNReal := by
  simp [windowOf, h]

end LagrangianIntermittency.Provider
