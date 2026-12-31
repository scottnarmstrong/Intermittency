module

import AnomalousScaling.Provider.sub_mem_cellIndex
public import AnomalousScaling.Frozen.Defs.subcubeIndex

/-! # `sub_mem_cellIndex` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- A cell of a triadic subcube lies in the bigger cube. -/
theorem sub_mem_cellIndex {n k l : ℤ} (hkl : k ≤ l) {w v x : Fin d → ℤ}
    (hw : w - v ∈ cellIndex d n k) (hv : v - x ∈ subcubeIndex d n k l) :
    w - x ∈ cellIndex d n l :=
  by exact AnomalousScaling.Provider.sub_mem_cellIndex hkl hw hv

end

end AnomalousScaling
