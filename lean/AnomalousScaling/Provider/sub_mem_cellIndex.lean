module

public import AnomalousScaling.Frozen.Defs.subcubeIndex
import AnomalousScaling.Model.BlockTyping.Basic

/-! Proof of the theorem `sub_mem_cellIndex`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem sub_mem_cellIndex {n k l : ℤ} (hkl : k ≤ l) {w v x : Fin d → ℤ}
    (hw : w - v ∈ cellIndex d n k) (hv : v - x ∈ subcubeIndex d n k l) :
    w - x ∈ cellIndex d n l := by
  exact Model.sub_mem_cellIndex hkl hw hv

end

end AnomalousScaling.Provider
