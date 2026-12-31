module

public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.Defs.holderHalfSeminorm

/-! # `sizeDelta` (Section 3.5)

The diffusivity is `sigmaBar M`.
-/

@[expose] public section

open Homogenization Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `δ_i(U,g) = σ̄_i⁻¹ 3^(i/2) [g]_{C^{0,1/2}(U)}` on a cube of side `3^i`. -/
def sizeDelta (M : ABKModel d) (i : ℤ) (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal ((sigmaBar M i)⁻¹ * (3 : ℝ) ^ ((i : ℝ) / 2)) * holderHalfSeminorm U g

end

end AZCondensed
