module

public import AnomalousScaling.SecondOrder.Crude.Chain

/-! Proof of the theorem `IntermittentField.soCentre_iff` (`sections/01-statements.tex:562-567`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem soCentre_iff {n k : ℤ} (hnk : n ≤ k) (y x : Fin d → ℤ) :
    ((∀ i, (3 : ℤ) ^ (k - n).toNat ∣ x i) ∧ y - x ∈ cellIndex d n k) ↔
      x = SecondOrder.soCentre n (k + 2) y := by
  have hk : k + 2 - 2 = k := by omega
  have hk' : k + 2 - 2 - n = k - n := by omega
  constructor
  · rintro ⟨hx, hy⟩
    exact (SecondOrder.soCentre_eq (n := n) (l := k + 2) (by omega) (by rwa [hk']) (by rwa [hk])).symm
  · rintro rfl
    exact ⟨fun i ↦ by simpa only [hk'] using SecondOrder.soCentre_dvd n (k + 2) y i,
      by simpa only [hk] using SecondOrder.sub_soCentre_mem (n := n) (l := k + 2) (by omega) y⟩

end IntermittentField.Provider
