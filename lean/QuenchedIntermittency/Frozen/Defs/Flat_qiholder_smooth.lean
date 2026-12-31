module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import QuenchedIntermittency.Frozen.Defs.Flat_instCoeFunQiHolderSpaceForallReal
public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_Dbar

/-! # `Flat.qiholder_smooth`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

/-- The restrictions to `D̄` of the smooth functions, inside `C^{0,1/2}(D̄)`. -/
@[expose] def qiholder_smooth (d : ℕ) :
    Submodule ℝ (qiHolderSpace (qiholder_Dbar d) (1 / 2)) where
  carrier := {u | ∃ f : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ ∀ x : qiholder_Dbar d, u x = f x}
  zero_mem' := ⟨0, contDiff_const, fun x ↦ by simp⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    exact ⟨f + g, hf.add hg, fun x ↦ by simp [hu x, hv x]⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    exact ⟨c • f, hf.const_smul c, fun x ↦ by simp [hu x]⟩

end QuenchedIntermittency.Flat
