module

public import AZCondensed.Frozen.Defs.coeffField
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence

/-! Forcing after restriction and changing the cutoff. -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- Equation (6.9). The forcing on V after changing from a_j to a_i. The difference of coefficients
equals k_j − k_i, with the cutoff convention. -/
def restrictionForcing (M : ABKModel d) (i j : ℤ) (V : Set (Vec d))
    (ω : ℤ → ShellField d) (u : Vec d → ℝ) (g : Vec d → Vec d) : Vec d → Vec d :=
  fun x ↦ g x + (u x - volumeAverage V u) •
    skewFieldDiv (fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x) x

end

end AZCondensed
