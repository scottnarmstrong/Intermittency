module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Cell averages of integrable functions

Elementary facts about `cellAvg` over a finite set of cells (Corollary 3.8). -/

public section

open MeasureTheory
open scoped BigOperators

namespace IntermittentField.Corollaries.Wedge

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A cell average of nonnegative numbers is nonnegative. -/
theorem wedge_cellAvg_nonneg {S : Set (Fin d → ℤ)} {f : S → ℝ} (h : ∀ y, 0 ≤ f y) :
    0 ≤ AnomalousScaling.cellAvg S f :=
  div_nonneg (finsum_nonneg h) (Nat.cast_nonneg _)

/-- A cell average of integrable functions is integrable. -/
theorem wedge_integrable_cellAvg {S : Set (Fin d → ℤ)} (hS : S.Finite) {F : (Fin d → ℤ) → Ω → ℝ}
    (h : ∀ y ∈ S, Integrable (F y) P) :
    Integrable (fun ω ↦ AnomalousScaling.cellAvg S fun y ↦ F y ω) P := by
  have := hS.to_subtype
  let := Fintype.ofFinite S
  simp only [AnomalousScaling.cellAvg, finsum_eq_sum_of_fintype]
  exact (integrable_finsetSum _ fun (y : S) _ ↦ h y y.2).div_const _

end IntermittentField.Corollaries.Wedge
