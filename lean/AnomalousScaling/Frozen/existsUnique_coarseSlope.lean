module

import AnomalousScaling.Provider.existsUnique_coarseSlope
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.coarseCorrection

/-! # `existsUnique_coarseSlope` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- Well-definedness of the coarse slope: `ξ ↦ ∇ℓ(w_z[ξ], W'_i)` is linear. -/
theorem existsUnique_coarseSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) :
    ∃! S : Mat d, ∀ ξ, matVecMul S ξ = affineSlope (cube (latticePt n i.1.2) L')
      (cube_isDomain _ L') (coarseCorrection M hs i ω ξ) :=
  by exact AnomalousScaling.Provider.existsUnique_coarseSlope M hs i ω

end

end AnomalousScaling
