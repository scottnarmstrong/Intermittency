module

public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.subcube_subset_cube

/-! # `blockFresh` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The fresh matrix of the block, `T_z = T_{□_m,h}(I_z)`, `h = m − L`. -/
def blockFresh (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : Mat d :=
  freshMatrix M (latticePt n 0) m (m - L).toNat (cube (latticePt n i.1.1) (L - 2))
    (subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1)) ω

end

end AnomalousScaling
