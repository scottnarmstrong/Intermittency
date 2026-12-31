module

import AnomalousScaling.Provider.eq_affineSlope_iff
public import AnomalousScaling.Frozen.Defs.affineSlope

/-! # `eq_affineSlope_iff` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The characterization of `∇ℓ(w, U)`. -/
theorem eq_affineSlope_iff (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (w : ScalarL2 U) (g : Vec d) :
    g = affineSlope U hU w ↔ ∃ c : ℝ, Algsuperdiff.Section4.Support.IsAffineMinimizer U w c g :=
  by exact AnomalousScaling.Provider.eq_affineSlope_iff U hU w g

end

end AnomalousScaling
