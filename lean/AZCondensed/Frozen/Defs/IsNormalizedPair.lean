module

public import AZCondensed.Frozen.Defs.normalizedSize
public import Algsuperdiff.Section4.Support.Dirichlet

/-! # `IsNormalizedPair` (Section 3.5)

With ABK's divergence-form weak equation with the paper's sign of the divergence forcing.
-/

@[expose] public section

open Homogenization Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The pair consists of a weak solution and a forcing on a cube of side `3^i`,
with normalization `𝒩_U(u,g) ≤ 1`. -/
def IsNormalizedPair (M : ABKModel d) (i : ℤ) (U : Set (Vec d))
    (a : CoeffField d) (u : H1Function U) (g : VectorL2 U) : Prop :=
  IsDivFormWeakSolutionOn a U u g ∧ normalizedSize M i U u g ≤ 1

end

end AZCondensed
