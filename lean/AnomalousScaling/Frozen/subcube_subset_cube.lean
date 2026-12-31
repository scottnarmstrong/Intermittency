module

import AnomalousScaling.Provider.subcube_subset_cube
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.subcubeIndex

/-! # `subcube_subset_cube` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- A cube of scale `k' ≤ k` centred at a centre of `3^{k−2}ℤ^d ∩ (x + □_{l−2})`, `k ≤ l`,
is a measurable subset of `x + □_l` of positive measure. -/
theorem subcube_subset_cube {n k k' l : ℤ} (hk' : k' ≤ k) (hkl : k ≤ l) {v x : Fin d → ℤ}
    (hv : v - x ∈ subcubeIndex d n (k - 2) (l - 2)) :
    MeasurableSet (cube (latticePt n v) k') ∧ cube (latticePt n v) k' ⊆ cube (latticePt n x) l ∧
      0 < volume (cube (latticePt n v) k') :=
  by exact AnomalousScaling.Provider.subcube_subset_cube hk' hkl hv

end

end AnomalousScaling
