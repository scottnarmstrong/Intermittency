module

public import AnomalousScaling.FirstOrder.Defs.Lattice

/-!
# Good-event thresholds

Use `measurableSet_isFoGood` from OneShell3 for measurable finite families.
-/

public section

open Homogenization

namespace AnomalousScaling.FirstOrder

/-- Lowering the threshold preserves goodness. -/
theorem IsFoGood.mono_threshold {d : ℕ} [NeZero d] {ι : Type*}
    {s σ δ δ' : ℝ} {L' : ℤ} {x : ι → Vec d} {mV : ι → ℤ}
    {η : ι → CoeffField d} (h : IsFoGood s σ L' δ x mV η) (hδ : δ ≤ δ') :
    IsFoGood s σ L' δ' x mV η :=
  fun i y l hq ↦ (h i y l hq).trans hδ

end AnomalousScaling.FirstOrder
