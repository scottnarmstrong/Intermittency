module

import AnomalousScaling.Provider.existsUnique_affineSlope
public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Algsuperdiff.Section4.Support.AffineExcess

/-! # `existsUnique_affineSlope` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- Well-definedness of `∇ℓ(w, U)`: the slope of the affine function closest to `w` in `L²(U)`
is unique. -/
theorem existsUnique_affineSlope {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (w : ScalarL2 U) :
    ∃! g : Vec d, ∃ c : ℝ, Algsuperdiff.Section4.Support.IsAffineMinimizer U w c g :=
  by exact AnomalousScaling.Provider.existsUnique_affineSlope hU w

end

end AnomalousScaling
