module

public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.cube
public import Homogenization.CoarseGraining.Definitions

/-! # `freshPairMatrix` (Section 7.1 and Section 8.1)

 -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The fresh comparison matrix, used for `L ≤ m` and `cube z (L - 2) ⊆ cube x m`. -/
def freshPairMatrix (M : ABKModel d) (x z : Vec d) (m L : ℤ) (ω : ℤ → ShellField d) : Mat d :=
  1 + volumeAverageMat (cube z (L - 2)) (freshTensor M x m (m - L).toNat ω)

end

end AZCondensed
