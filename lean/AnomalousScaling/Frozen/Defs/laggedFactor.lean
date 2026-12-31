module

public import AnomalousScaling.Frozen.Defs.blockFresh

/-! # `laggedFactor` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The lagged factor `P_i = (I + T_{W_z,jh}(I'_i))(I + T_z)`, `jh = L − L'`. -/
def laggedFactor (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : Mat d :=
  (1 + freshMatrix M (latticePt n i.1.1) L (L - L').toNat (cube (latticePt n i.1.2) (L' - 2))
    (subcube_subset_cube (by omega) hs.2.1 i.2.2) ω) * (1 + blockFresh M hs i ω)

end

end AnomalousScaling
