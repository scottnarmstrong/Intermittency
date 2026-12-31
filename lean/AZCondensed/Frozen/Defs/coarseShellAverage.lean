module

public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section3.Cutoff.Finite
public import Homogenization.CoarseGraining.Definitions

/-! # `coarseShellAverage` (Section 2.1 and Section 3.4) -/

@[expose] public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `H_{Q,L} = (k_L - k_{min(m,L)})_Q` for `Q = z + □_m`, using the paper's finite shell sum as the version of
the cutoff difference. -/
def coarseShellAverage (z : Vec d) (m L : ℤ) (ω : ℤ → ShellField d) : Mat d :=
  volumeAverageMat (cube z m) (Cutoff.finiteShellIncrement ω (min m L) L)

end

end AZCondensed
