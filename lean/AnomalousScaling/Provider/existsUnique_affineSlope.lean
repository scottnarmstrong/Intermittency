module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Algsuperdiff.Section4.Support.AffineExcess
import AnomalousScaling.Model.Basic.AffineSlope

/-! Proof of the theorem `existsUnique_affineSlope`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}

theorem existsUnique_affineSlope {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (w : ScalarL2 U) :
    ∃! g : Vec d, ∃ c : ℝ, Algsuperdiff.Section4.Support.IsAffineMinimizer U w c g := by
  exact Model.existsUnique_affineSlope hU w

end

end AnomalousScaling.Provider
