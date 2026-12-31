module

import AnomalousScaling.Provider.memLp_affine_sub
public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `memLp_affine_sub` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- The function `x ↦ (ξ·x + w(x)) − (ξ'·x + w'(x))` of two affine-plus-`L²` functions lies in
`L²(V)` for bounded `V ⊆ U' ⊆ U`. -/
theorem memLp_affine_sub {U U' V : Set (Vec d)} (hV : V ⊆ U') (hU' : U' ⊆ U)
    (hb : Bornology.IsBounded V) (ξ ξ' : Vec d) (w : ScalarL2 U) (w' : ScalarL2 U') :
    MemLp (fun x ↦ vecDot ξ x + w x - (vecDot ξ' x + w' x)) 2 (volume.restrict V) :=
  by exact AnomalousScaling.Provider.memLp_affine_sub hV hU' hb ξ ξ' w w'

end

end AnomalousScaling
