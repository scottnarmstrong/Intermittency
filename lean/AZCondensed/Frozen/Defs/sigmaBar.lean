module

public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Characterization

/-! # `sigmaBar` (Section 2.1) -/

@[expose] public section

open Algsuperdiff.Section3

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The scalar homogenized diffusivity of `a_m`, characterized by
`Annealed.sigmaBar_characterization` as the unique positive scalar giving the
isotropic infinite-volume annealed full-block limit of the cutoff law. -/
def sigmaBar (M : ABKModel d) (m : ℤ) : ℝ := (Annealed.sigmaBar M m).1

end

end AZCondensed
