module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Shared.Subdivision

/-! # Subdivision of the family of a single rotated cube -/

public section

open Homogenization

namespace AnomalousScaling.Root

variable {d : ℕ}

theorem rootCentred_subdivision [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : ℤ) :
    IsSubdivisionClosed (subcubeFamily R 0 i) :=
  Weighted.isSubdivisionClosed_subcubeFamily hR 0 i

end AnomalousScaling.Root
