module

import LagrangianIntermittency.Provider.windowOf_apply
public import LagrangianIntermittency.Frozen.Defs.windowOf

/-! # `windowOf_apply`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:362-364`. -/

public section

open Filter
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Characterization of `windowOf`: where `s ↦ f(sτ)` is continuous on `[a,b]`, `windowOf a b τ f`
is that function. -/
theorem windowOf_apply {E : Type*} [TopologicalSpace E] [Zero E] {a b τ : ℝ} {f : ℝ≥0 → E}
    (h : Continuous (fun s : Set.Icc a b ↦ f ((s : ℝ) * τ).toNNReal)) (s : Set.Icc a b) :
    windowOf a b τ f s = f ((s : ℝ) * τ).toNNReal :=
  by exact LagrangianIntermittency.Provider.windowOf_apply h s

end

end LagrangianIntermittency
