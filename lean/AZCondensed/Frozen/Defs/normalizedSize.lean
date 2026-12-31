module

public import AZCondensed.Frozen.Defs.sizeDelta
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Homogenization.Sobolev.L2Ambient

/-! # `normalizedSize` (Section 3.5)

As in the paper, `sizeDelta` has the coefficient `1`, and the diffusivity is `sigmaBar M`. The function
`oscillationScaled` of the library Superdiffusion is the oscillation of the paper, normalized by the scale.
-/

@[expose] public section

open Homogenization Algsuperdiff.Section3 Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `𝒩_U(u,g) = M(U,u) + δ_i(U,g)` on a cube of side `3^i`. -/
def normalizedSize (M : ABKModel d) (i : ℤ) (U : Set (Vec d))
    (u : H1Function U) (g : VectorL2 U) : ℝ≥0∞ :=
  ENNReal.ofReal (oscillationScaled i U u.toFun) + sizeDelta M i U g

end

end AZCondensed
