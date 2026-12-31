module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.subcubeIndex
import AnomalousScaling.Model.BlockTyping.Basic

/-! Proof of the theorem `subcube_subset_cube`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem subcube_subset_cube {n k k' l : ℤ} (hk' : k' ≤ k) (hkl : k ≤ l) {v x : Fin d → ℤ}
    (hv : v - x ∈ subcubeIndex d n (k - 2) (l - 2)) :
    MeasurableSet (cube (latticePt n v) k') ∧ cube (latticePt n v) k' ⊆ cube (latticePt n x) l ∧
      0 < volume (cube (latticePt n v) k') := by
  exact Model.subcube_subset_cube hk' hkl hv

end

end AnomalousScaling.Provider
