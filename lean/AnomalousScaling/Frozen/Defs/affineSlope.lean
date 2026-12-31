module

public import AnomalousScaling.Frozen.existsUnique_affineSlope

/-! # `affineSlope` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `∇ℓ(w, U)`, the slope of the affine function closest to `w` in `L²(U)`. -/
def affineSlope (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (w : ScalarL2 U) : Vec d :=
  Classical.choose (existsUnique_affineSlope hU w)

end

end AnomalousScaling
