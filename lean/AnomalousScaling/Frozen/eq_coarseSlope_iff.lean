module

import AnomalousScaling.Provider.eq_coarseSlope_iff
public import AnomalousScaling.Frozen.Defs.coarseSlope

/-! # `eq_coarseSlope_iff` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The characterization of `Σ_i`: `Σ_i ξ = ∇ℓ(w_z[ξ], W'_i)`. -/
theorem eq_coarseSlope_iff (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (S : Mat d) :
    S = coarseSlope M hs i ω ↔ ∀ ξ, matVecMul S ξ = affineSlope (cube (latticePt n i.1.2) L')
      (cube_isDomain _ L') (coarseCorrection M hs i ω ξ) :=
  by exact AnomalousScaling.Provider.eq_coarseSlope_iff M hs i ω S

end

end AnomalousScaling
